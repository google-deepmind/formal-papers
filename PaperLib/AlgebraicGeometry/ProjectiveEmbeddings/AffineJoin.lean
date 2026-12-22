module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.FiniteStability
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Affine Krull Dimension, Scale-Invariant Cones, Secant Cones, and Affine Joins

This module develops an affine Krull dimension API `MvPolynomial.affineDim` for arbitrary subsets
`S ⊆ (ι → K)` over any field `K` and finite coordinate type `ι`, together with scale-invariant
cones, secant cones, and affine Zariski joins.

For `S ⊆ (ι → K)`, `MvPolynomial.affineDim S` is the natural-number Krull dimension of
`K[X_ι] ⧸ I(S)`, normalized to `0` on `∅` and agreeing with `ringKrullDim (K[X_ι] ⧸ I(S))` on
nonempty `S`. Without irreducibility assumptions, we establish Zariski-closure invariance,
monotonicity, union max-equality, linear-equivalence invariance, exact subspace dimension over
infinite fields, polynomial-map and linear-map monotonicity, Cartesian product subadditivity, and
the sum-with-subspace bound `affineDim (S + W) ≤ affineDim S + Module.finrank K W`.

On top of `affineDim`, we define `MvPolynomial.IsScaleInvariantCone`, `MvPolynomial.secantCone`,
and `MvPolynomial.affineJoin`, prove the affine linear-projection secant criterion, establish sharp
dimension bounds for affine joins (`≤ affineDim A + affineDim B` for cones and `+ 2` in general)
and secant cones (`≤ affineDim A + affineDim B + 1`, or `+ 0` for cones), and give sharpness
witnesses over `ℝ`.

## Main declarations

- `MvPolynomial.affineDim`, `MvPolynomial.affineDim_def`,
  `MvPolynomial.ringKrullDim_quotient_vanishingIdeal_eq_affineDim`,
  `MvPolynomial.affineDim_empty`, `MvPolynomial.affineDim_singleton`,
  `MvPolynomial.affineDim_zariskiClosure`, `MvPolynomial.affineDim_mono`,
  `MvPolynomial.affineDim_le_card`, `MvPolynomial.vanishingIdeal_ne_bot_of_affineDim_lt_card`,
  `MvPolynomial.affineDim_univ`: affine Krull dimension and basic properties.
- `MvPolynomial.affineDim_image_linearEquiv`, `MvPolynomial.affineDim_submodule`,
  `MvPolynomial.affineDim_union`, `MvPolynomial.affineDim_union_le`,
  `MvPolynomial.affineDim_image_poly_le`, `MvPolynomial.affineDim_image_linearMap_le`,
  `MvPolynomial.affineDim_prod_le`, `MvPolynomial.affineDim_add_le`,
  `MvPolynomial.affineDim_add_submodule_le`: invariance, union, functoriality, product, and
  subspace-sum dimension bounds.
- `MvPolynomial.IsScaleInvariantCone`, `MvPolynomial.isScaleInvariantCone_iff`,
  `MvPolynomial.IsScaleInvariantCone.zero_mem_of_nonempty`,
  `MvPolynomial.isScaleInvariantCone_zariskiClosure`,
  `MvPolynomial.isScaleInvariantCone_submodule`, `MvPolynomial.isScaleInvariantCone_union`,
  `MvPolynomial.isScaleInvariantCone_add`: scale-invariant cones.
- `MvPolynomial.secantCone`, `MvPolynomial.secantCone_def`, `MvPolynomial.mem_secantCone_iff`,
  `MvPolynomial.isScaleInvariantCone_secantCone`, `MvPolynomial.sub_subset_secantCone`,
  `MvPolynomial.ker_inter_secantCone_subset_zero_iff`,
  `MvPolynomial.injOn_iff_ker_inter_secantCone_subset_zero`: secant cones and secant criterion.
- `MvPolynomial.affineJoin`, `MvPolynomial.affineJoin_def`,
  `MvPolynomial.isClosed_zariskiClosure_affineJoin`, `MvPolynomial.isScaleInvariantCone_affineJoin`,
  `MvPolynomial.sub_subset_affineJoin`, `MvPolynomial.secantCone_subset_affineJoin`,
  `MvPolynomial.affineJoin_eq_zariskiClosure_add_of_isScaleInvariantCone`,
  `MvPolynomial.affineJoin_comm`, `MvPolynomial.affineJoin_mono`,
  `MvPolynomial.affineJoin_empty_left`, `MvPolynomial.affineJoin_empty_right`: affine joins.
- `MvPolynomial.affineDim_affineJoin_le_of_isScaleInvariantCone`,
  `MvPolynomial.affineDim_affineJoin_le`, `MvPolynomial.affineDim_secantCone_le`,
  `MvPolynomial.affineDim_secantCone_le_of_isScaleInvariantCone`: join and secant-cone bounds.
- `MvPolynomial.affineDim_affineJoin_coordAxes_real`,
  `MvPolynomial.affineDim_affineJoin_singletons_real`: sharpness and non-cone witnesses over `ℝ`.
-/

@[expose] public section

open scoped TensorProduct

namespace MvPolynomial

/-! ### Private algebraic helpers -/

section PrivateHelpers

private lemma eval_aeval_eq_eval {R σ ι : Type*} [CommSemiring R] (P : σ → MvPolynomial ι R)
    (q : MvPolynomial σ R) (x : ι → R) :
    eval x (aeval P q) = eval (fun s ↦ eval x (P s)) q := by
  simpa [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun (comp_aeval P (aeval x)) q

private lemma linearMap_apply_eq_sum {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : (ι → K) →ₗ[K] (σ → K)) (x : ι → K) (s : σ) :
    f x s = ∑ i : ι, f (Pi.single i 1) s * x i := by
  conv_lhs => rw [show x = ∑ i : ι, x i • Pi.single i (1 : K) by ext i; simp [Pi.single_apply]]
  simp [Finset.sum_apply, mul_comm]

private noncomputable def linearMapAlgHom {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : (ι → K) →ₗ[K] (σ → K)) : MvPolynomial σ K →ₐ[K] MvPolynomial ι K :=
  aeval fun s : σ ↦ ∑ i : ι, C (f (Pi.single i 1) s) * X i

private lemma eval_linearMapAlgHom {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : (ι → K) →ₗ[K] (σ → K)) (q : MvPolynomial σ K) (x : ι → K) :
    eval x (linearMapAlgHom f q) = eval (f x) q := by
  have h := eval_aeval_eq_eval (fun s : σ ↦ ∑ i : ι, C (f (Pi.single i 1) s) * X i) q x
  change eval x (aeval _ q) = eval (f x) q; rw [h]
  exact congrArg (fun y ↦ eval y q) (_root_.funext fun s ↦ by simp [linearMap_apply_eq_sum f x s])

private lemma linearMapAlgHom_comp {K ι σ τ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (g : (σ → K) →ₗ[K] (τ → K)) (f : (ι → K) →ₗ[K] (σ → K)) :
    (linearMapAlgHom f).comp (linearMapAlgHom g) = linearMapAlgHom (g.comp f) := by
  refine algHom_ext fun t ↦ ?_
  simp only [linearMapAlgHom, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C,
    MvPolynomial.algebraMap_eq, Finset.mul_sum, LinearMap.comp_apply]
  simp_rw [← mul_assoc]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, linearMap_apply_eq_sum g, map_sum (C : K →+* MvPolynomial ι K)]
  exact congrArg (· * X i) (Finset.sum_congr rfl fun _ _ ↦ (C_mul ..).symm)

private lemma linearMapAlgHom_id {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] :
    linearMapAlgHom (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) = AlgHom.id K (MvPolynomial ι K) :=
  algHom_ext fun i ↦ by simp [linearMapAlgHom, Pi.single_apply]

private lemma ringKrullDim_quotient_inf {R : Type*} [CommRing R] (I J : Ideal R) :
    ringKrullDim (R ⧸ (I ⊓ J)) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  refine le_antisymm ?_ (max_le
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_left))
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_right)))
  rw [ringKrullDim_quotient]; refine iSup_le fun l ↦ ?_
  rcases (l 0).val.isPrime.inf_le.mp (l 0).property with hI | hJ
  · rw [ringKrullDim_quotient I]
    let l' : LTSeries {p : PrimeSpectrum R | I ≤ p.asIdeal} :=
      ⟨l.length, fun k ↦ ⟨(l k).val, hI.trans (l.monotone (Fin.zero_le k))⟩, fun k ↦ l.step k⟩
    exact le_trans (Order.LTSeries.length_le_krullDim l') (le_max_left _ _)
  · rw [ringKrullDim_quotient J]
    let l' : LTSeries {p : PrimeSpectrum R | J ≤ p.asIdeal} :=
      ⟨l.length, fun k ↦ ⟨(l k).val, hJ.trans (l.monotone (Fin.zero_le k))⟩, fun k ↦ l.step k⟩
    exact le_trans (Order.LTSeries.length_le_krullDim l') (le_max_right _ _)

private lemma ringKrullDim_le_of_injective_of_finiteType {K A B : Type*} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (φ : B →ₐ[K] A) (hφ : Function.Injective φ) :
    ringKrullDim B ≤ ringKrullDim A := by
  refine iSup_le fun l ↦ ?_
  have : (l 0).asIdeal.IsPrime := (l 0).isPrime
  obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (J := (l 0).asIdeal) bot_le
  have hp_prime : p.IsPrime := hp_min.1.1
  have hl_le : (l.length : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ p) := by
    rw [ringKrullDim_quotient p]
    let l' : LTSeries {q : PrimeSpectrum B | p ≤ q.asIdeal} :=
      ⟨l.length, fun k ↦ ⟨l k, hp_le.trans (l.monotone (Fin.zero_le k))⟩, fun k ↦ l.step k⟩
    exact Order.LTSeries.length_le_krullDim l'
  have hbot : (⊥ : Ideal A).comap φ.toRingHom ≤ p := fun b hb ↦ by
    have hb0 : b = 0 := hφ (by simpa [Ideal.mem_comap] using hb); simp [hb0]
  obtain ⟨P, _, hP_prime, hP_le⟩ := Ideal.exists_ideal_comap_le_prime p (⊥ : Ideal A) hbot
  have hP_comap : P.comap φ.toRingHom = p :=
    le_antisymm hP_le (hp_min.2 ⟨hP_prime.comap φ.toRingHom, bot_le⟩ hP_le)
  let ψ : B ⧸ p →ₐ[K] A ⧸ P :=
    Ideal.Quotient.liftₐ p ((Ideal.Quotient.mkₐ K P).comp φ) fun b hb ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact (hP_comap ▸ hb : b ∈ P.comap φ.toRingHom)
  have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).mpr fun x hx ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hP_comap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  have : IsDomain (B ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr hp_prime
  have : IsDomain (A ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP_prime
  have : Algebra.FiniteType K (B ⧸ p) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  have htr : (Algebra.trdeg K (B ⧸ p)).toNat ≤ (Algebra.trdeg K (A ⧸ P)).toNat := by
    have hlift := lift_trdeg_le_of_injective ψ hψ_inj
    have hfin := trdeg_lt_aleph0_of_finiteType (R := K) (S := A ⧸ P)
    simpa [Cardinal.toNat_lift] using
      Cardinal.toNat_le_toNat hlift (Cardinal.lift_lt_aleph0.mpr hfin)
  calc (l.length : WithBot ℕ∞)
      ≤ ringKrullDim (B ⧸ p) := hl_le
    _ = ((Algebra.trdeg K (B ⧸ p)).toNat : WithBot ℕ∞) := TauCeti.ringKrullDim_eq_toNat_trdeg K _
    _ ≤ ((Algebra.trdeg K (A ⧸ P)).toNat : WithBot ℕ∞) := by exact_mod_cast htr
    _ = ringKrullDim (A ⧸ P) := (TauCeti.ringKrullDim_eq_toNat_trdeg K _).symm
    _ ≤ ringKrullDim A := ringKrullDim_quotient_le P

end PrivateHelpers

/-! ### Affine Krull dimension -/

section AffineDim

variable {K ι σ : Type*} [Field K]

/-- The affine Krull dimension of a subset `S ⊆ (ι → K)`, defined as the natural-number Krull
dimension of the coordinate ring `K[X_ι] ⧸ I(S)` (normalized to `0` on `∅`). -/
noncomputable def affineDim (S : Set (ι → K)) : ℕ :=
  ((ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S)).unbotD 0).toNat

/-- Definitional unfolding of `MvPolynomial.affineDim`. -/
theorem affineDim_def (S : Set (ι → K)) :
    affineDim S = ((ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S)).unbotD 0).toNat :=
  rfl

/-- For a nonempty subset `S ⊆ (ι → K)` with finite `ι`, the Krull dimension of `K[X_ι] ⧸ I(S)`
equals `(affineDim S : WithBot ℕ∞)` exactly (neither `⊥` nor `⊤`). -/
theorem ringKrullDim_quotient_vanishingIdeal_eq_affineDim [Finite ι] {S : Set (ι → K)}
    (hS : S.Nonempty) :
    ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S) = (affineDim S : WithBot ℕ∞) := by
  have : Fintype ι := Fintype.ofFinite ι
  let I := vanishingIdeal K S; obtain ⟨x, hx⟩ := hS
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ by
    simpa using mem_vanishingIdeal_iff.mp (h.symm ▸ Submodule.mem_top : (1 : _) ∈ I) x hx
  have : Algebra.FiniteType K (MvPolynomial ι K ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have : FiniteRingKrullDim (MvPolynomial ι K ⧸ I) := TauCeti.finiteRingKrullDim_of_finiteType K _
  cases hd : ringKrullDim (MvPolynomial ι K ⧸ I) with
  | bot => exact (ringKrullDim_ne_bot (R := MvPolynomial ι K ⧸ I) hd).elim
  | coe a => cases a with
    | top => exact (ringKrullDim_ne_top (R := MvPolynomial ι K ⧸ I) hd).elim
    | coe n => simp [affineDim_def, I, hd]

/-- The affine Krull dimension of the empty set is `0`. -/
@[simp]
theorem affineDim_empty : affineDim (∅ : Set (ι → K)) = 0 := by
  rw [affineDim_def, vanishingIdeal_empty]
  have : Subsingleton (MvPolynomial ι K ⧸ (⊤ : Ideal (MvPolynomial ι K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  simp [ringKrullDim_eq_bot_of_subsingleton]

/-- Every singleton `{x} ⊆ (ι → K)` has affine Krull dimension `0`. -/
@[simp]
theorem affineDim_singleton (x : ι → K) : affineDim ({x} : Set (ι → K)) = 0 := by
  have hker : vanishingIdeal K ({x} : Set (ι → K)) =
      RingHom.ker (aeval x : MvPolynomial ι K →ₐ[K] K).toRingHom := by
    ext f; simp [mem_vanishingIdeal_iff, RingHom.mem_ker]
  let eqv := (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (aeval x : MvPolynomial ι K →ₐ[K] K))
      fun c ↦ ⟨C c, by simp⟩)
  have hdim : ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K ({x} : Set (ι → K))) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv eqv.toRingEquiv, ringKrullDim_eq_zero_of_field]
  simp [affineDim_def, hdim]

/-- Affine Krull dimension is invariant under Zariski closure. -/
@[simp]
theorem affineDim_zariskiClosure (S : Set (ι → K)) :
    affineDim (zariskiClosure K S) = affineDim S := by
  rw [affineDim_def, affineDim_def, vanishingIdeal_zariskiClosure]

/-- Affine Krull dimension is monotone under set inclusion. -/
theorem affineDim_mono [Finite ι] {S T : Set (ι → K)} (hST : S ⊆ T) :
    affineDim S ≤ affineDim T := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hdim := ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono (k := K) hST))
    rw [ringKrullDim_quotient_vanishingIdeal_eq_affineDim hS,
      ringKrullDim_quotient_vanishingIdeal_eq_affineDim (hS.mono hST)] at hdim
    exact_mod_cast hdim

/-- The affine Krull dimension of any subset of `ι → K` is at most `Fintype.card ι`. -/
theorem affineDim_le_card [Fintype ι] (S : Set (ι → K)) : affineDim S ≤ Fintype.card ι := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hle := ringKrullDim_quotient_le (vanishingIdeal K S)
    rw [ringKrullDim_quotient_vanishingIdeal_eq_affineDim hS,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card] at hle
    exact_mod_cast hle

private lemma affineDim_eq_card_of_vanishingIdeal_eq_bot [Fintype ι] {S : Set (ι → K)}
    (hbot : vanishingIdeal K S = ⊥) : affineDim S = Fintype.card ι := by
  have hdim : ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S) = Fintype.card ι := by
    rw [hbot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card]
  rw [affineDim_def, hdim]; simp

/-- If `affineDim S < Fintype.card ι`, then `vanishingIdeal K S ≠ ⊥`, so some nonzero polynomial
vanishes identically on `S`. -/
theorem vanishingIdeal_ne_bot_of_affineDim_lt_card [Fintype ι] {S : Set (ι → K)}
    (h : affineDim S < Fintype.card ι) : vanishingIdeal K S ≠ ⊥ := fun hbot ↦ by
  have := affineDim_eq_card_of_vanishingIdeal_eq_bot hbot; omega

/-- Over an infinite field `K`, the whole affine space `ι → K` has affine Krull dimension
`Fintype.card ι`. -/
@[simp]
theorem affineDim_univ [Infinite K] [Fintype ι] :
    affineDim (Set.univ : Set (ι → K)) = Fintype.card ι := by
  have hpi := vanishingIdeal_pi_eq_bot (k := K) (K := K) (s := fun _ : ι ↦ (Set.univ : Set K))
    (fun _ ↦ Set.infinite_univ)
  rw [show Set.univ.pi (fun _ : ι ↦ (Set.univ : Set K)) = Set.univ by ext; simp] at hpi
  exact affineDim_eq_card_of_vanishingIdeal_eq_bot hpi

/-- Affine Krull dimension is invariant under invertible `K`-linear coordinate changes. -/
theorem affineDim_image_linearEquiv [Finite ι] (e : (ι → K) ≃ₗ[K] (σ → K))
    (S : Set (ι → K)) : affineDim (e '' S) = affineDim S := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Module.Finite K (σ → K) := .equiv e
  have : Module.Finite K (σ →₀ K) := .of_injective Finsupp.lcoeFun DFunLike.coe_injective
  have : Finite σ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := σ))
  have : Fintype σ := Fintype.ofFinite σ
  let φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial ι K :=
    AlgEquiv.ofAlgHom (linearMapAlgHom e.toLinearMap) (linearMapAlgHom e.symm.toLinearMap)
      (by rw [linearMapAlgHom_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, linearMapAlgHom_id])
      (by rw [linearMapAlgHom_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, linearMapAlgHom_id])
  have hmem : ∀ q : MvPolynomial σ K,
      q ∈ vanishingIdeal K (e '' S) ↔ φ q ∈ vanishingIdeal K S := fun q ↦ by
    rw [mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
    exact ⟨fun h x hx ↦ by
        simpa [φ, aeval_eq_eval, eval_linearMapAlgHom] using h (e x) ⟨x, hx, rfl⟩,
      by rintro h _ ⟨x, hx, rfl⟩; simpa [φ, aeval_eq_eval, eval_linearMapAlgHom] using h x hx⟩
  have hmap : vanishingIdeal K S =
      Ideal.map φ.toRingEquiv.toRingHom (vanishingIdeal K (e '' S)) := by
    ext p; rw [Ideal.mem_map_iff_of_surjective φ.toRingEquiv.toRingHom φ.surjective]
    exact ⟨fun hp ↦ ⟨φ.symm p, (hmem (φ.symm p)).mpr (by simpa using hp), φ.apply_symm_apply p⟩,
      by rintro ⟨q, hq, rfl⟩; exact (hmem q).mp hq⟩
  rw [affineDim_def, affineDim_def,
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ φ.toRingEquiv hmap)]

/-- Over an infinite field `K`, every `K`-linear subspace `W ≤ (ι → K)` has affine Krull dimension
equal to its vector-space dimension `Module.finrank K W`. -/
theorem affineDim_submodule [Infinite K] [Finite ι] (W : Submodule K (ι → K)) :
    affineDim (W : Set (ι → K)) = Module.finrank K W := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let b₁ := Module.finBasis K W; let b₂ := Module.finBasis K W'
  let e : (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W') → K) ≃ₗ[K] (ι → K) :=
    ((LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
      (LinearEquiv.prodCongr b₁.equivFun.symm b₂.equivFun.symm)).trans
      (Submodule.prodEquivOfIsCompl W W' hcompl)
  let Z : Set (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W') → K) :=
    Set.range fun x : Fin (Module.finrank K W) → K ↦ Sum.elim x 0
  have hW_eq : (W : Set (ι → K)) = e '' Z := by
    ext v; constructor
    · intro hv
      refine ⟨Sum.elim (b₁.equivFun ⟨v, hv⟩) 0, ⟨b₁.equivFun ⟨v, hv⟩, rfl⟩, ?_⟩
      change (b₁.equivFun.symm (b₁.equivFun ⟨v, hv⟩) : ι → K) + (b₂.equivFun.symm 0 : ι → K) = v
      simp
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      change (b₁.equivFun.symm x : ι → K) + (b₂.equivFun.symm 0 : ι → K) ∈ W
      rw [map_zero, ZeroMemClass.coe_zero, add_zero]; exact (b₁.equivFun.symm x).property
  rw [hW_eq, affineDim_image_linearEquiv e Z]
  let π : MvPolynomial (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W')) K →ₐ[K]
      MvPolynomial (Fin (Module.finrank K W)) K :=
    aeval (Sum.elim X 0)
  have hπ_surj : Function.Surjective π := fun p ↦
    ⟨rename Sum.inl p, AlgHom.congr_fun (algHom_ext fun i ↦ by simp [π] :
      π.comp (rename Sum.inl) = AlgHom.id K _) p⟩
  have hker : vanishingIdeal K Z = RingHom.ker π.toRingHom := by
    ext f
    rw [mem_vanishingIdeal_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have harg : ∀ x : Fin (Module.finrank K W) → K,
        (fun s : Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W') ↦
          eval x (Sum.elim (X : Fin (Module.finrank K W) → _)
            (0 : Fin (Module.finrank K W') → _) s)) = Sum.elim x 0 :=
      fun x ↦ _root_.funext fun s ↦ by cases s <;> simp
    constructor
    · intro hf; refine MvPolynomial.funext fun x ↦ ?_
      rw [map_zero, show π f = aeval (Sum.elim X 0) f from rfl, eval_aeval_eq_eval, harg]
      simpa [aeval_eq_eval] using hf (Sum.elim x 0) ⟨x, rfl⟩
    · rintro hf _ ⟨x, rfl⟩; dsimp only
      rw [aeval_eq_eval, ← harg x, ← eval_aeval_eq_eval]; change eval x (π f) = 0
      rw [hf, map_zero]
  let eqv := (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := π) hπ_surj)
  have hdim : ringKrullDim (MvPolynomial _ K ⧸ vanishingIdeal K Z) = Module.finrank K W := by
    rw [ringKrullDim_eq_of_ringEquiv eqv.toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [affineDim_def, hdim]; simp

/-- The affine Krull dimension of a union `S ∪ T` equals `max (affineDim S) (affineDim T)`. -/
theorem affineDim_union [Finite ι] (S T : Set (ι → K)) :
    affineDim (S ∪ T) = max (affineDim S) (affineDim T) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hvan : vanishingIdeal K (S ∪ T) = vanishingIdeal K S ⊓ vanishingIdeal K T := by
    ext p; simp [mem_vanishingIdeal_iff, or_imp, forall_and]
  have hdim : ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K (S ∪ T)) =
      max (ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S))
        (ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K T)) := by
    rw [hvan, ringKrullDim_quotient_inf]
  rw [ringKrullDim_quotient_vanishingIdeal_eq_affineDim (hS.mono Set.subset_union_left),
    ringKrullDim_quotient_vanishingIdeal_eq_affineDim hS,
    ringKrullDim_quotient_vanishingIdeal_eq_affineDim hT] at hdim
  have hmax : max (affineDim S : WithBot ℕ∞) (affineDim T : WithBot ℕ∞) =
      ((max (affineDim S) (affineDim T) : ℕ) : WithBot ℕ∞) := by
    rcases le_total (affineDim S) (affineDim T) with h | h
    · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
    · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]
  rw [hmax] at hdim; exact_mod_cast hdim

/-- Upper bound `affineDim (S ∪ T) ≤ max (affineDim S) (affineDim T)` for unions. -/
theorem affineDim_union_le [Finite ι] (S T : Set (ι → K)) :
    affineDim (S ∪ T) ≤ max (affineDim S) (affineDim T) :=
  (affineDim_union S T).le

/-- **Polynomial-map monotonicity**: the image of `S ⊆ (ι → K)` under any polynomial map
`P : σ → MvPolynomial ι K` has affine Krull dimension at most `affineDim S`. -/
theorem affineDim_image_poly_le [Finite ι] [Finite σ] (P : σ → MvPolynomial ι K)
    (S : Set (ι → K)) :
    affineDim ((fun x s ↦ eval x (P s)) '' S) ≤ affineDim S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have : Fintype ι := Fintype.ofFinite ι; have : Fintype σ := Fintype.ofFinite σ
  let f : (ι → K) → (σ → K) := fun x s ↦ eval x (P s)
  let α : MvPolynomial σ K →ₐ[K] MvPolynomial ι K := aeval P
  have hcomap : vanishingIdeal K (f '' S) = (vanishingIdeal K S).comap α.toRingHom := by
    ext q
    rw [mem_vanishingIdeal_iff, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mem_vanishingIdeal_iff]
    constructor
    · intro h x hx
      rw [aeval_eq_eval, show α q = aeval P q from rfl, eval_aeval_eq_eval]
      simpa [aeval_eq_eval, f] using h (f x) ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩; have hx' := h x hx
      rw [aeval_eq_eval, show α q = aeval P q from rfl, eval_aeval_eq_eval] at hx'
      simpa [aeval_eq_eval, f] using hx'
  let A := MvPolynomial ι K ⧸ vanishingIdeal K S
  let B := MvPolynomial σ K ⧸ vanishingIdeal K (f '' S)
  let φ : B →ₐ[K] A :=
    Ideal.Quotient.liftₐ (vanishingIdeal K (f '' S))
      ((Ideal.Quotient.mkₐ K (vanishingIdeal K S)).comp α) fun q hq ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact (hcomap ▸ hq : q ∈ (vanishingIdeal K S).comap α.toRingHom)
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun y hy ↦ by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq_zero_iff_mem, hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hy
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have hdim := ringKrullDim_le_of_injective_of_finiteType φ hφ_inj
  rw [show ringKrullDim B = (affineDim (f '' S) : WithBot ℕ∞) from
      ringKrullDim_quotient_vanishingIdeal_eq_affineDim (hS.image f),
    show ringKrullDim A = (affineDim S : WithBot ℕ∞) from
      ringKrullDim_quotient_vanishingIdeal_eq_affineDim hS] at hdim
  exact_mod_cast hdim

/-- **Linear-map monotonicity**: the image of `S ⊆ (ι → K)` under any `K`-linear map
`f : (ι → K) →ₗ[K] (σ → K)` has affine Krull dimension at most `affineDim S`. -/
theorem affineDim_image_linearMap_le [Finite ι] [Finite σ] (f : (ι → K) →ₗ[K] (σ → K))
    (S : Set (ι → K)) : affineDim (f '' S) ≤ affineDim S := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let P : σ → MvPolynomial ι K := fun s ↦ ∑ i : ι, C (f (Pi.single i 1) s) * X i
  have hf : (fun x s ↦ eval x (P s)) = ⇑f :=
    _root_.funext fun x ↦ _root_.funext fun s ↦ by simp [P, linearMap_apply_eq_sum f x s]
  rw [← hf]; exact affineDim_image_poly_le P S

/-- **Product dimension bound**: for `S ⊆ (ι → K)` and `T ⊆ (σ → K)`, the Cartesian product
`{z : ι ⊕ σ → K | (z ∘ Sum.inl) ∈ S ∧ (z ∘ Sum.inr) ∈ T}` has affine Krull dimension at most
`affineDim S + affineDim T`. -/
theorem affineDim_prod_le [Finite ι] [Finite σ] (S : Set (ι → K)) (T : Set (σ → K)) :
    affineDim {z : ι ⊕ σ → K | (z ∘ Sum.inl) ∈ S ∧ (z ∘ Sum.inr) ∈ T} ≤
      affineDim S + affineDim T := by
  let P : Set (ι ⊕ σ → K) := {z | (z ∘ Sum.inl) ∈ S ∧ (z ∘ Sum.inr) ∈ T}
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  rcases T.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hPne : P.Nonempty := ⟨Sum.elim x₀ y₀, by simpa [P, Function.comp_def] using ⟨hx₀, hy₀⟩⟩
  have : Fintype ι := Fintype.ofFinite ι; have : Fintype σ := Fintype.ofFinite σ
  let A := MvPolynomial ι K ⧸ vanishingIdeal K S
  let B := MvPolynomial σ K ⧸ vanishingIdeal K T
  let Cq := MvPolynomial (ι ⊕ σ) K ⧸ vanishingIdeal K P
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let g₁ : A →ₐ[K] Cq :=
    Ideal.Quotient.liftₐ (vanishingIdeal K S)
      ((Ideal.Quotient.mkₐ K (vanishingIdeal K P)).comp (rename Sum.inl)) fun p hp ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
          mem_vanishingIdeal_iff]
        exact fun z hz ↦ by
          simpa [aeval_eq_eval, eval_rename] using mem_vanishingIdeal_iff.mp hp (z ∘ Sum.inl) hz.1
  let g₂ : B →ₐ[K] Cq :=
    Ideal.Quotient.liftₐ (vanishingIdeal K T)
      ((Ideal.Quotient.mkₐ K (vanishingIdeal K P)).comp (rename Sum.inr)) fun q hq ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
          mem_vanishingIdeal_iff]
        exact fun z hz ↦ by
          simpa [aeval_eq_eval, eval_rename] using mem_vanishingIdeal_iff.mp hq (z ∘ Sum.inr) hz.2
  let ψ : A ⊗[K] B →ₐ[K] Cq := Algebra.TensorProduct.lift g₁ g₂ fun _ _ ↦ Commute.all _ _
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction f using MvPolynomial.induction_on with
    | C c =>
      refine ⟨(algebraMap K A c) ⊗ₜ 1, ?_⟩
      simp only [ψ, Algebra.TensorProduct.lift_tmul, AlgHom.commutes, map_one, mul_one]; rfl
    | add p q ihp ihq =>
      obtain ⟨u, hu⟩ := ihp; obtain ⟨v, hv⟩ := ihq
      exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
    | mul_X p s ihp =>
      obtain ⟨u, hu⟩ := ihp
      cases s with
      | inl i =>
        refine ⟨u * (Ideal.Quotient.mkₐ K _ (X i) ⊗ₜ 1), ?_⟩
        rw [map_mul, hu, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (rename Sum.inl (X i)) = _
        rw [rename_X, map_mul]
      | inr j =>
        refine ⟨u * (1 ⊗ₜ Ideal.Quotient.mkₐ K _ (X j)), ?_⟩
        rw [map_mul, hu, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (rename Sum.inr (X j)) = _
        rw [rename_X, map_mul]
  have hdim := ringKrullDim_le_of_surjective ψ.toRingHom hψ_surj
  rw [TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType A B,
    show ringKrullDim Cq = (affineDim P : WithBot ℕ∞) from
      ringKrullDim_quotient_vanishingIdeal_eq_affineDim hPne,
    show ringKrullDim A = (affineDim S : WithBot ℕ∞) from
      ringKrullDim_quotient_vanishingIdeal_eq_affineDim ⟨x₀, hx₀⟩,
    show ringKrullDim B = (affineDim T : WithBot ℕ∞) from
      ringKrullDim_quotient_vanishingIdeal_eq_affineDim ⟨y₀, hy₀⟩] at hdim
  exact_mod_cast hdim

private lemma affineDim_prod_univ_le [Finite ι] [Fintype σ] (S : Set (ι → K)) :
    affineDim {z : ι ⊕ σ → K | (z ∘ Sum.inl) ∈ S} ≤ affineDim S + Fintype.card σ := by
  have hset : {z : ι ⊕ σ → K | (z ∘ Sum.inl) ∈ S} =
      {z : ι ⊕ σ → K | (z ∘ Sum.inl) ∈ S ∧ (z ∘ Sum.inr) ∈ (Set.univ : Set (σ → K))} := by
    ext; simp
  rw [hset]
  exact (affineDim_prod_le S Set.univ).trans (Nat.add_le_add_left (affineDim_le_card _) _)

/-- **Minkowski sum dimension bound**: the pointwise sum `{z | ∃ a ∈ A, ∃ b ∈ B, z = a + b}`
has affine Krull dimension at most `affineDim A + affineDim B`. -/
theorem affineDim_add_le [Finite ι] (A B : Set (ι → K)) :
    affineDim {z : ι → K | ∃ a ∈ A, ∃ b ∈ B, z = a + b} ≤ affineDim A + affineDim B := by
  let addMap : (ι ⊕ ι → K) →ₗ[K] (ι → K) :=
    { toFun := fun z ↦ (z ∘ Sum.inl) + (z ∘ Sum.inr)
      map_add' := fun _ _ ↦ by ext i; simp only [Pi.add_apply, Function.comp_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext i; simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, RingHom.id_apply,
          smul_eq_mul, mul_add] }
  let P : Set (ι ⊕ ι → K) := {z | (z ∘ Sum.inl) ∈ A ∧ (z ∘ Sum.inr) ∈ B}
  have himg : addMap '' P = {z : ι → K | ∃ a ∈ A, ∃ b ∈ B, z = a + b} := by
    ext z
    exact ⟨by rintro ⟨w, ⟨ha, hb⟩, rfl⟩; exact ⟨w ∘ Sum.inl, ha, w ∘ Sum.inr, hb, rfl⟩,
      by rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨Sum.elim a b, ⟨by simpa [Function.comp_def] using ha,
        by simpa [Function.comp_def] using hb⟩, by ext i; rfl⟩⟩
  rw [← himg]; exact (affineDim_image_linearMap_le addMap P).trans (affineDim_prod_le A B)

/-- **Sum-with-subspace dimension bound**: for any subset `S ⊆ (ι → K)` and any `K`-linear
subspace `W ≤ (ι → K)`, `affineDim (S + W) ≤ affineDim S + Module.finrank K W`. -/
theorem affineDim_add_submodule_le [Finite ι] (S : Set (ι → K)) (W : Submodule K (ι → K)) :
    affineDim {z : ι → K | ∃ s ∈ S, ∃ w ∈ W, z = s + w} ≤
      affineDim S + Module.finrank K W := by
  have : Fintype ι := Fintype.ofFinite ι
  let d := Module.finrank K W; let b := Module.finBasis K W
  let f : (ι ⊕ Fin d → K) →ₗ[K] (ι → K) :=
    { toFun := fun z ↦ (z ∘ Sum.inl) + ∑ j : Fin d, z (Sum.inr j) • (b j : ι → K)
      map_add' := fun _ _ ↦ by
        ext i; simp only [Pi.add_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by
        ext i; simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, Finset.sum_apply,
          smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc] }
  let P : Set (ι ⊕ Fin d → K) := {z | (z ∘ Sum.inl) ∈ S}
  have himg : f '' P = {z : ι → K | ∃ s ∈ S, ∃ w ∈ W, z = s + w} := by
    ext z; constructor
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨x ∘ Sum.inl, hxS, ∑ j : Fin d, x (Sum.inr j) • (b j : ι → K),
        Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (b j).property, rfl⟩
    · rintro ⟨s, hs, w, hw, rfl⟩
      let c : Fin d → K := b.equivFun ⟨w, hw⟩
      refine ⟨Sum.elim s c, by simpa [P, Function.comp_def] using hs, ?_⟩
      change s + ∑ j : Fin d, c j • (b j : ι → K) = s + w; congr 1
      have hrep := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      rw [Submodule.coe_sum] at hrep; simp only [Submodule.coe_smul_of_tower] at hrep; exact hrep
  rw [← himg]
  simpa [d] using (affineDim_image_linearMap_le f P).trans (affineDim_prod_univ_le S)

end AffineDim

/-! ### Scale-invariant cones and secant cones -/

section Cones

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (K) in
/-- A subset `S ⊆ V` is a *scale-invariant cone* over `K` if it is closed under multiplication by
every scalar `c : K`. -/
def IsScaleInvariantCone (S : Set V) : Prop :=
  ∀ (c : K), ∀ v ∈ S, c • v ∈ S

/-- Definitional unfolding of `MvPolynomial.IsScaleInvariantCone`. -/
@[grind =]
theorem isScaleInvariantCone_iff {S : Set V} :
    IsScaleInvariantCone K S ↔ ∀ (c : K), ∀ v ∈ S, c • v ∈ S :=
  Iff.rfl

/-- Every nonempty scale-invariant cone contains `0`. -/
theorem IsScaleInvariantCone.zero_mem_of_nonempty {S : Set V} (hS : IsScaleInvariantCone K S)
    (hne : S.Nonempty) : (0 : V) ∈ S := by
  obtain ⟨v, hv⟩ := hne; simpa using hS 0 v hv

/-- Every `K`-linear subspace is a scale-invariant cone. -/
theorem isScaleInvariantCone_submodule (W : Submodule K V) :
    IsScaleInvariantCone K (W : Set V) :=
  fun c _ hv ↦ W.smul_mem c hv

/-- The union of two scale-invariant cones is a scale-invariant cone. -/
theorem isScaleInvariantCone_union {A B : Set V} (hA : IsScaleInvariantCone K A)
    (hB : IsScaleInvariantCone K B) : IsScaleInvariantCone K (A ∪ B) :=
  fun c v hv ↦ hv.elim (fun h ↦ Or.inl (hA c v h)) (fun h ↦ Or.inr (hB c v h))

/-- The pointwise sum of two scale-invariant cones is a scale-invariant cone. -/
theorem isScaleInvariantCone_add {A B : Set V} (hA : IsScaleInvariantCone K A)
    (hB : IsScaleInvariantCone K B) :
    IsScaleInvariantCone K {z : V | ∃ a ∈ A, ∃ b ∈ B, z = a + b} := by
  rintro c _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨c • a, hA c a ha, c • b, hB c b hb, smul_add c a b⟩

variable (K) in
/-- The *secant cone* of two subsets `A, B ⊆ V`: all scalar multiples `t • (a - b)` of secant
chords `a - b` with `a ∈ A` and `b ∈ B`. -/
def secantCone (A B : Set V) : Set V :=
  {z : V | ∃ a ∈ A, ∃ b ∈ B, ∃ t : K, z = t • (a - b)}

/-- Definitional unfolding of `MvPolynomial.secantCone`. -/
theorem secantCone_def (A B : Set V) :
    secantCone K A B = {z : V | ∃ a ∈ A, ∃ b ∈ B, ∃ t : K, z = t • (a - b)} :=
  rfl

/-- Membership characterization for `MvPolynomial.secantCone`. -/
@[simp, grind =]
theorem mem_secantCone_iff {A B : Set V} {z : V} :
    z ∈ secantCone K A B ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ t : K, z = t • (a - b) :=
  Iff.rfl

/-- Every secant cone is scale-invariant. -/
theorem isScaleInvariantCone_secantCone (A B : Set V) :
    IsScaleInvariantCone K (secantCone K A B) := by
  rintro c _ ⟨a, ha, b, hb, t, rfl⟩
  exact ⟨a, ha, b, hb, c * t, (mul_smul c t (a - b)).symm⟩

/-- The difference set `{a - b | a ∈ A, b ∈ B}` is contained in `secantCone K A B`. -/
theorem sub_subset_secantCone (A B : Set V) :
    {z : V | ∃ a ∈ A, ∃ b ∈ B, z = a - b} ⊆ secantCone K A B := by
  rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, 1, (one_smul K _).symm⟩

/-- **Affine Secant Criterion**: for a `K`-linear map `f : V →ₗ[K] W`, `ker f ∩ secantCone K A B`
is contained in `{0}` if and only if `f` separates all distinct pairs `a ∈ A`, `b ∈ B`. -/
theorem ker_inter_secantCone_subset_zero_iff {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (A B : Set V) :
    ((LinearMap.ker f : Set V) ∩ secantCone K A B ⊆ {0}) ↔
      ∀ a ∈ A, ∀ b ∈ B, f a = f b → a = b := by
  constructor
  · intro h a ha b hb hfab
    have hmem : a - b ∈ (LinearMap.ker f : Set V) ∩ secantCone K A B :=
      ⟨by simp [LinearMap.mem_ker, hfab], sub_subset_secantCone A B ⟨a, ha, b, hb, rfl⟩⟩
    exact sub_eq_zero.mp (Set.mem_singleton_iff.mp (h hmem))
  · rintro h _ ⟨hker, a, ha, b, hb, t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, map_sub, smul_eq_zero] at hker
    rcases hker with rfl | hfab
    · simp
    · simp [h a ha b hb (sub_eq_zero.mp hfab)]

/-- A `K`-linear map `f : V →ₗ[K] W` is injective on `S` if and only if
`ker f ∩ secantCone K S S ⊆ {0}`. -/
theorem injOn_iff_ker_inter_secantCone_subset_zero {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (S : Set V) :
    Set.InjOn f S ↔ ((LinearMap.ker f : Set V) ∩ secantCone K S S ⊆ {0}) :=
  (ker_inter_secantCone_subset_zero_iff f S S).symm

end Cones

/-! ### Affine Zariski joins and dimension bounds -/

section AffineJoin

variable {K ι : Type*} [Field K]

/-- The Zariski closure of a scale-invariant cone is again a scale-invariant cone. -/
theorem isScaleInvariantCone_zariskiClosure {S : Set (ι → K)}
    (hS : IsScaleInvariantCone K S) : IsScaleInvariantCone K (zariskiClosure K S) := by
  intro c v hv
  have hpoly := image_zariskiClosure_subset_zariskiClosure_image
    (k := K) (P := fun i : ι ↦ C c * X i) S ⟨v, hv, rfl⟩
  have hfn : (fun x : ι → K ↦ fun i : ι ↦ aeval x (C c * X i)) = (c • ·) :=
    _root_.funext fun x ↦ _root_.funext fun i ↦ by simp
  rw [hfn] at hpoly
  exact (zariskiClosure K).monotone (by rintro _ ⟨y, hy, rfl⟩; exact hS c y hy) hpoly

variable (K) in
/-- The *affine Zariski join* of `A, B ⊆ (ι → K)`: the Zariski closure of all two-term linear
combinations `s • a + t • b` with `a ∈ A`, `b ∈ B`, and `s, t ∈ K`. -/
def affineJoin (A B : Set (ι → K)) : Set (ι → K) :=
  zariskiClosure K {z : ι → K | ∃ a ∈ A, ∃ b ∈ B, ∃ s t : K, z = s • a + t • b}

/-- Definitional unfolding of `MvPolynomial.affineJoin`. -/
theorem affineJoin_def (A B : Set (ι → K)) :
    affineJoin K A B =
      zariskiClosure K {z : ι → K | ∃ a ∈ A, ∃ b ∈ B, ∃ s t : K, z = s • a + t • b} :=
  rfl

/-- `affineJoin K A B` is Zariski closed. -/
theorem isClosed_zariskiClosure_affineJoin (A B : Set (ι → K)) :
    (zariskiClosure K).IsClosed (affineJoin K A B) :=
  (zariskiClosure K).isClosed_closure _

/-- `affineJoin K A B` is a scale-invariant cone. -/
theorem isScaleInvariantCone_affineJoin (A B : Set (ι → K)) :
    IsScaleInvariantCone K (affineJoin K A B) := by
  apply isScaleInvariantCone_zariskiClosure
  rintro c _ ⟨a, ha, b, hb, s, t, rfl⟩
  exact ⟨a, ha, b, hb, c * s, c * t, by rw [smul_add, mul_smul, mul_smul]⟩

/-- The difference set `{a - b | a ∈ A, b ∈ B}` is contained in `affineJoin K A B`. -/
theorem sub_subset_affineJoin (A B : Set (ι → K)) :
    {z : ι → K | ∃ a ∈ A, ∃ b ∈ B, z = a - b} ⊆ affineJoin K A B := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (zariskiClosure K).le_closure _
    ⟨a, ha, b, hb, 1, -1, by rw [one_smul, neg_one_smul, sub_eq_add_neg]⟩

/-- The secant cone `secantCone K A B` is contained in `affineJoin K A B`. -/
theorem secantCone_subset_affineJoin (A B : Set (ι → K)) :
    secantCone K A B ⊆ affineJoin K A B := by
  rintro _ ⟨a, ha, b, hb, t, rfl⟩
  exact (zariskiClosure K).le_closure _
    ⟨a, ha, b, hb, t, -t, by rw [smul_sub, sub_eq_add_neg, neg_smul]⟩

/-- For scale-invariant cones `A` and `B`, `affineJoin K A B` is the Zariski closure of the
pointwise sum `A + B`. -/
theorem affineJoin_eq_zariskiClosure_add_of_isScaleInvariantCone {A B : Set (ι → K)}
    (hA : IsScaleInvariantCone K A) (hB : IsScaleInvariantCone K B) :
    affineJoin K A B = zariskiClosure K {z : ι → K | ∃ a ∈ A, ∃ b ∈ B, z = a + b} := by
  rw [affineJoin_def]; congr 1; ext z
  exact ⟨by rintro ⟨a, ha, b, hb, s, t, rfl⟩; exact ⟨s • a, hA s a ha, t • b, hB t b hb, rfl⟩,
    by rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, 1, 1, by simp⟩⟩

/-- `affineJoin` is symmetric in its two set arguments. -/
theorem affineJoin_comm (A B : Set (ι → K)) : affineJoin K A B = affineJoin K B A := by
  rw [affineJoin_def, affineJoin_def]; congr 1; ext z
  exact ⟨by rintro ⟨a, ha, b, hb, s, t, rfl⟩; exact ⟨b, hb, a, ha, t, s, add_comm _ _⟩,
    by rintro ⟨b, hb, a, ha, t, s, rfl⟩; exact ⟨a, ha, b, hb, s, t, add_comm _ _⟩⟩

/-- `affineJoin` is monotone in both arguments. -/
theorem affineJoin_mono {A A' B B' : Set (ι → K)} (hA : A ⊆ A') (hB : B ⊆ B') :
    affineJoin K A B ⊆ affineJoin K A' B' :=
  (zariskiClosure K).monotone <| by
    rintro _ ⟨a, ha, b, hb, s, t, rfl⟩; exact ⟨a, hA ha, b, hB hb, s, t, rfl⟩

/-- The affine join with the empty set on the left is empty. -/
@[simp]
theorem affineJoin_empty_left (B : Set (ι → K)) :
    affineJoin K (∅ : Set (ι → K)) B = ∅ := by
  rw [affineJoin_def, show {z : ι → K | ∃ a ∈ (∅ : Set (ι → K)), ∃ b ∈ B,
    ∃ s t : K, z = s • a + t • b} = ∅ by ext; simp, zariskiClosure_empty]

/-- The affine join with the empty set on the right is empty. -/
@[simp]
theorem affineJoin_empty_right (A : Set (ι → K)) :
    affineJoin K A (∅ : Set (ι → K)) = ∅ := by
  rw [affineJoin_comm, affineJoin_empty_left]

/-- **Cone join dimension bound**: if `A` and `B` are scale-invariant cones in `ι → K`, then
`affineDim (affineJoin K A B) ≤ affineDim A + affineDim B`. -/
theorem affineDim_affineJoin_le_of_isScaleInvariantCone [Finite ι] {A B : Set (ι → K)}
    (hA : IsScaleInvariantCone K A) (hB : IsScaleInvariantCone K B) :
    affineDim (affineJoin K A B) ≤ affineDim A + affineDim B := by
  rw [affineJoin_eq_zariskiClosure_add_of_isScaleInvariantCone hA hB, affineDim_zariskiClosure]
  exact affineDim_add_le A B

/-- **Unconditional affine join dimension bound**: for arbitrary subsets `A, B ⊆ (ι → K)`
(without assuming scale invariance), `affineDim (affineJoin K A B) ≤ affineDim A + affineDim B + 2`.
-/
theorem affineDim_affineJoin_le [Finite ι] (A B : Set (ι → K)) :
    affineDim (affineJoin K A B) ≤ affineDim A + affineDim B + 2 := by
  rw [affineJoin_def, affineDim_zariskiClosure]
  let P : ι → MvPolynomial ((ι ⊕ ι) ⊕ Fin 2) K :=
    fun i ↦ X (Sum.inr 0) * X (Sum.inl (Sum.inl i)) + X (Sum.inr 1) * X (Sum.inl (Sum.inr i))
  let AB : Set (ι ⊕ ι → K) := {w | (w ∘ Sum.inl) ∈ A ∧ (w ∘ Sum.inr) ∈ B}
  let U : Set ((ι ⊕ ι) ⊕ Fin 2 → K) := {z | (z ∘ Sum.inl) ∈ AB}
  have himg : (fun z i ↦ eval z (P i)) '' U =
      {z : ι → K | ∃ a ∈ A, ∃ b ∈ B, ∃ s t : K, z = s • a + t • b} := by
    ext y; constructor
    · rintro ⟨z, ⟨ha, hb⟩, rfl⟩
      exact ⟨(z ∘ Sum.inl) ∘ Sum.inl, ha, (z ∘ Sum.inl) ∘ Sum.inr, hb,
        z (Sum.inr 0), z (Sum.inr 1), by ext i; simp [P]⟩
    · rintro ⟨a, ha, b, hb, s, t, rfl⟩
      exact ⟨Sum.elim (Sum.elim a b) ![s, t],
        ⟨by simpa [Function.comp_def] using ha, by simpa [Function.comp_def] using hb⟩,
        by ext i; simp [P]⟩
  rw [← himg]
  calc affineDim ((fun z i ↦ eval z (P i)) '' U)
      ≤ affineDim U := affineDim_image_poly_le P U
    _ ≤ affineDim AB + Fintype.card (Fin 2) := affineDim_prod_univ_le AB
    _ ≤ affineDim A + affineDim B + 2 := Nat.add_le_add_right (affineDim_prod_le A B) 2

/-- **Secant cone dimension bound**: for arbitrary subsets `A, B ⊆ (ι → K)`,
`affineDim (secantCone K A B) ≤ affineDim A + affineDim B + 1`. -/
theorem affineDim_secantCone_le [Finite ι] (A B : Set (ι → K)) :
    affineDim (secantCone K A B) ≤ affineDim A + affineDim B + 1 := by
  let P : ι → MvPolynomial ((ι ⊕ ι) ⊕ Unit) K :=
    fun i ↦ X (Sum.inr ()) * (X (Sum.inl (Sum.inl i)) - X (Sum.inl (Sum.inr i)))
  let AB : Set (ι ⊕ ι → K) := {w | (w ∘ Sum.inl) ∈ A ∧ (w ∘ Sum.inr) ∈ B}
  let U : Set ((ι ⊕ ι) ⊕ Unit → K) := {z | (z ∘ Sum.inl) ∈ AB}
  have himg : (fun z i ↦ eval z (P i)) '' U = secantCone K A B := by
    ext y; constructor
    · rintro ⟨z, ⟨ha, hb⟩, rfl⟩
      exact ⟨(z ∘ Sum.inl) ∘ Sum.inl, ha, (z ∘ Sum.inl) ∘ Sum.inr, hb, z (Sum.inr ()),
        by ext i; simp [P]⟩
    · rintro ⟨a, ha, b, hb, t, rfl⟩
      exact ⟨Sum.elim (Sum.elim a b) (fun _ ↦ t),
        ⟨by simpa [Function.comp_def] using ha, by simpa [Function.comp_def] using hb⟩,
        by ext i; simp [P]⟩
  rw [← himg]
  calc affineDim ((fun z i ↦ eval z (P i)) '' U)
      ≤ affineDim U := affineDim_image_poly_le P U
    _ ≤ affineDim AB + Fintype.card Unit := affineDim_prod_univ_le AB
    _ ≤ affineDim A + affineDim B + 1 := Nat.add_le_add_right (affineDim_prod_le A B) 1

/-- **Cone secant-cone dimension bound**: if `A` and `B` are scale-invariant cones in `ι → K`,
then `affineDim (secantCone K A B) ≤ affineDim A + affineDim B`. -/
theorem affineDim_secantCone_le_of_isScaleInvariantCone [Finite ι] {A B : Set (ι → K)}
    (hA : IsScaleInvariantCone K A) (hB : IsScaleInvariantCone K B) :
    affineDim (secantCone K A B) ≤ affineDim A + affineDim B :=
  (affineDim_mono (secantCone_subset_affineJoin A B)).trans
    (affineDim_affineJoin_le_of_isScaleInvariantCone hA hB)

end AffineJoin

/-! ### Concrete sharpness and non-cone witnesses over `ℝ` -/

section ConcreteWitnesses

/-- **Line-join witness in `ℝ³`**: the first two coordinate axes in `Fin 3 → ℝ` are scale-invariant
cones of affine Krull dimension `1`, and their affine Zariski join is the `xy`-plane
`{v : Fin 3 → ℝ | v 2 = 0}` of affine Krull dimension `2 = 1 + 1`. -/
theorem affineDim_affineJoin_coordAxes_real :
    let L₁ : Set (Fin 3 → ℝ) := (Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ)} :
      Submodule ℝ (Fin 3 → ℝ))
    let L₂ : Set (Fin 3 → ℝ) := (Submodule.span ℝ {Pi.single (1 : Fin 3) (1 : ℝ)} :
      Submodule ℝ (Fin 3 → ℝ))
    IsScaleInvariantCone ℝ L₁ ∧ IsScaleInvariantCone ℝ L₂ ∧
      affineDim L₁ = 1 ∧ affineDim L₂ = 1 ∧
      affineJoin ℝ L₁ L₂ = {v : Fin 3 → ℝ | v 2 = 0} ∧
      affineDim (affineJoin ℝ L₁ L₂) = 2 := by
  let S₁ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ)}
  let S₂ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {Pi.single (1 : Fin 3) (1 : ℝ)}
  let p : (Fin 3 → ℝ) →ₗ[ℝ] (Unit → ℝ) :=
    LinearMap.pi fun _ : Unit ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
  let W : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker p
  have hne0 : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ≠ 0 :=
    fun h ↦ by simpa using congrFun h 0
  have hne1 : (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ≠ 0 :=
    fun h ↦ by simpa using congrFun h 1
  have hdim1 : affineDim (S₁ : Set (Fin 3 → ℝ)) = 1 := by
    rw [affineDim_submodule S₁, finrank_span_singleton hne0]
  have hdim2 : affineDim (S₂ : Set (Fin 3 → ℝ)) = 1 := by
    rw [affineDim_submodule S₂, finrank_span_singleton hne1]
  have hW_set : (W : Set (Fin 3 → ℝ)) = {v : Fin 3 → ℝ | v 2 = 0} := by
    ext v; simp [W, p, LinearMap.mem_ker, _root_.funext_iff]
  have hadd : {z : Fin 3 → ℝ | ∃ a ∈ (S₁ : Set _), ∃ b ∈ (S₂ : Set _), z = a + b} =
      (W : Set (Fin 3 → ℝ)) := by
    ext z; rw [hW_set]; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hb; simp
    · intro hz; have hz2 : z 2 = 0 := hz
      refine ⟨z 0 • Pi.single (0 : Fin 3) (1 : ℝ), Submodule.mem_span_singleton.mpr ⟨z 0, rfl⟩,
        z 1 • Pi.single (1 : Fin 3) (1 : ℝ), Submodule.mem_span_singleton.mpr ⟨z 1, rfl⟩, ?_⟩
      ext i; fin_cases i
      · simp
      · simp
      · simp [hz2]
  have hjoin : affineJoin ℝ (S₁ : Set (Fin 3 → ℝ)) (S₂ : Set (Fin 3 → ℝ)) =
      {v : Fin 3 → ℝ | v 2 = 0} := by
    rw [affineJoin_eq_zariskiClosure_add_of_isScaleInvariantCone
        (isScaleInvariantCone_submodule S₁) (isScaleInvariantCone_submodule S₂),
      hadd, show (W : Set (Fin 3 → ℝ)) = (LinearMap.ker p : Set (Fin 3 → ℝ)) from rfl,
      (zariskiClosure_isClosed_ker p).closure_eq, hW_set]
  have hW_dim : Module.finrank ℝ W = 2 := by
    have hsurj : LinearMap.range p = ⊤ :=
      LinearMap.range_eq_top.mpr fun f ↦ ⟨Pi.single 2 (f ()), by ext u; cases u; simp [p]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker p
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unit,
      Module.finrank_fin_fun] at hrn
    change Module.finrank ℝ (LinearMap.ker p) = 2; omega
  refine ⟨isScaleInvariantCone_submodule S₁, isScaleInvariantCone_submodule S₂, hdim1, hdim2,
    hjoin, ?_⟩
  rw [hjoin, ← hW_set, affineDim_submodule W, hW_dim]

/-- **Non-cone singleton sharpness witness in `ℝ²`**: `A = {(1, 0)}` and `B = {(0, 1)}` are non-cone
singletons of affine Krull dimension `0`, while `affineJoin ℝ A B = Set.univ` attains the sharp
unconditional upper bound `2 = 0 + 0 + 2` and `secantCone ℝ A B` attains `1 = 0 + 0 + 1`. -/
theorem affineDim_affineJoin_singletons_real :
    let A : Set (Fin 2 → ℝ) := {Pi.single (0 : Fin 2) (1 : ℝ)}
    let B : Set (Fin 2 → ℝ) := {Pi.single (1 : Fin 2) (1 : ℝ)}
    ¬ IsScaleInvariantCone ℝ A ∧
      affineDim A = 0 ∧ affineDim B = 0 ∧
      affineJoin ℝ A B = Set.univ ∧
      affineDim (affineJoin ℝ A B) = 2 ∧
      affineDim (secantCone ℝ A B) = 1 := by
  let e₀ : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Fin 2 → ℝ := Pi.single (1 : Fin 2) (1 : ℝ)
  have hnot_cone : ¬ IsScaleInvariantCone ℝ ({e₀} : Set (Fin 2 → ℝ)) := fun h ↦ by
    have h0 : (0 : Fin 2 → ℝ) ∈ ({e₀} : Set (Fin 2 → ℝ)) :=
      h.zero_mem_of_nonempty (Set.singleton_nonempty e₀)
    simpa [e₀] using congrFun (Set.mem_singleton_iff.mp h0) 0
  have hspan_univ : {z : Fin 2 → ℝ | ∃ a ∈ ({e₀} : Set _), ∃ b ∈ ({e₁} : Set _),
      ∃ s t : ℝ, z = s • a + t • b} = Set.univ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨e₀, rfl, e₁, rfl, z 0, z 1, by ext i; fin_cases i <;> simp [e₀, e₁]⟩
  have hjoin : affineJoin ℝ ({e₀} : Set (Fin 2 → ℝ)) ({e₁} : Set (Fin 2 → ℝ)) = Set.univ := by
    rw [affineJoin_def, hspan_univ, zariskiClosure_univ]
  have hsec_eq : secantCone ℝ ({e₀} : Set (Fin 2 → ℝ)) ({e₁} : Set (Fin 2 → ℝ)) =
      (Submodule.span ℝ {e₀ - e₁} : Set (Fin 2 → ℝ)) := by
    ext z; simp [secantCone_def, Submodule.mem_span_singleton, eq_comm]
  have hne_sub : e₀ - e₁ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [e₀, e₁] at h0
  refine ⟨hnot_cone, affineDim_singleton e₀, affineDim_singleton e₁, hjoin, ?_, ?_⟩
  · rw [hjoin, affineDim_univ, Fintype.card_fin]
  · rw [hsec_eq, affineDim_submodule, finrank_span_singleton hne_sub]

end ConcreteWitnesses

end MvPolynomial
