module

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.GradedAlgebra.Nakayama

/-!
# Homogeneous Colon Ideals, Saturations, and Graded Primary Decomposition

Ideal residuation, saturation, irrelevant saturation, homogeneous cores, and Lasker--Noether primary
decomposition for internally graded commutative semirings and rings:
- **Colon ideals and saturations**: homogeneity preservation over cancellative grading monoids
  without finite-generation assumptions, and bundled operations on `HomogeneousIdeal`.
- **Asymptotic degree equality**: characterization of equal irrelevant saturations on `ℕ`-graded
  semirings and Noetherian `ℕ`-graded rings (`HomogeneousIdeal.irrelevantSaturation_eq_iff`).
- **Graded Lasker--Noether theory**: homogeneous primary test, core-radical commutation,
  homogeneity of minimal and associated primes, homogeneous minimal primary decompositions, and
  primary-component filtering of irrelevant saturation, with `[Nontrivial]` polynomial witnesses.

## Main declarations

* `Ideal.IsHomogeneous.colon`, `Ideal.IsHomogeneous.pow`,
  `Ideal.IsHomogeneous.idealSaturation`, `Ideal.IsHomogeneous.elemSaturation`.
* `HomogeneousIdeal.colon`, `HomogeneousIdeal.mul_le_iff_le_colon`, `HomogeneousIdeal.saturation`,
  `HomogeneousIdeal.irrelevantSaturation`, `HomogeneousIdeal.irrelevantSaturation_eq_iff`.
* `Ideal.IsHomogeneous.isPrimary_iff`, `Ideal.homogeneousCore_radical`,
  `Ideal.IsPrimary.homogeneousCore`, `Ideal.IsPPrimary.homogeneousCore`,
  `Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes`,
  `Ideal.IsHomogeneous.exists_homogeneous_isMinimalPrimaryDecomposition`,
  `Ideal.IsHomogeneous.isHomogeneous_of_mem_associatedPrimes`,
  `Ideal.irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition`,
  `HomogeneousIdeal.toIdeal_irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition`,
  `Ideal.IsHomogeneous.irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition`.
* `HomogeneousIdeal.mvPolySq`, `HomogeneousIdeal.mvPolyCube`,
  `Ideal.irrelevantSaturation_embIdeal_eq_compIso`,
  `Ideal.strict_chain_irrelevantSaturation_embIdeal`.
-/

@[expose] public section

/-! ### Homogeneity of powers, colon ideals, and saturations -/

section HomogeneousPowers

variable {ι σ A : Type*} [CommSemiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Every natural-number power `K ^ n` of a homogeneous ideal `K` is homogeneous. -/
theorem Ideal.IsHomogeneous.pow {K : Ideal A} (hK : K.IsHomogeneous 𝒜) (n : ℕ) :
    (K ^ n).IsHomogeneous 𝒜 := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top 𝒜
  | succ n ih => rw [pow_succ]; exact ih.mul hK

namespace HomogeneousIdeal

/-- Natural-number power operation on bundled homogeneous ideals. -/
instance instPow : Pow (HomogeneousIdeal 𝒜) ℕ where
  pow K n := ⟨K.toIdeal ^ n, K.isHomogeneous.pow n⟩

/-- Underlying ideal of a natural-number power `K ^ n` of a homogeneous ideal. -/
@[simp, grind =]
theorem toIdeal_pow (K : HomogeneousIdeal 𝒜) (n : ℕ) :
    (K ^ n).toIdeal = K.toIdeal ^ n := rfl

/-- The zeroth power of a homogeneous ideal is `⊤`. -/
@[simp, grind =]
theorem pow_zero (K : HomogeneousIdeal 𝒜) : K ^ (0 : ℕ) = ⊤ :=
  HomogeneousIdeal.ext ((_root_.pow_zero K.toIdeal).trans Ideal.one_eq_top)

/-- Successor-exponent identity `K ^ (n + 1) = K ^ n * K` in `HomogeneousIdeal 𝒜`. -/
theorem pow_succ (K : HomogeneousIdeal 𝒜) (n : ℕ) : K ^ (n + 1) = K ^ n * K :=
  HomogeneousIdeal.ext (_root_.pow_succ K.toIdeal n)

end HomogeneousIdeal

end HomogeneousPowers

section HomogeneousColonAndSaturation

variable {ι σ A : Type*} [CommSemiring A] [DecidableEq ι] [AddMonoid ι] [IsRightCancelAdd ι]
  [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

private lemma proj_mul_of_right_mem {d : ι} {h : A} (hd : h ∈ 𝒜 d) (x : A) (i : ι) :
    GradedRing.proj 𝒜 (i + d) (x * h) = GradedRing.proj 𝒜 i x * h := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.sum_mul, map_sum]
  by_cases hi : i ∈ (DirectSum.decompose 𝒜 x).support
  · refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) fun hni ↦ absurd hi hni).trans ?_
    · exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) hd)
        (fun heq ↦ hki (add_right_cancel heq))
    · exact DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) hd)
  · rw [GradedRing.proj_apply, DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero, zero_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) hd)
      (fun heq ↦ hi (add_right_cancel heq ▸ hk))

private lemma colon_singleton_of_isRightCancelAdd {J : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    {h : A} (hh : SetLike.IsHomogeneousElem 𝒜 h) :
    (J.colon ({h} : Set A)).IsHomogeneous 𝒜 := by
  obtain ⟨d, hd⟩ := hh
  intro i x hx
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx ⊢
  rw [← GradedRing.proj_apply, ← proj_mul_of_right_mem hd x i, GradedRing.proj_apply]
  exact hJ (i + d) hx

/-- **Homogeneity of colon ideals.** Over a right-cancellative additive grading monoid, the colon
ideal `J.colon (K : Set A)` of any two homogeneous ideals `J, K : Ideal A` is homogeneous, without
assuming `K` is finitely generated. -/
theorem Ideal.IsHomogeneous.colon {J K : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    (hK : K.IsHomogeneous 𝒜) :
    (J.colon (K : Set A)).IsHomogeneous 𝒜 := by
  obtain ⟨S, rfl⟩ := (Ideal.IsHomogeneous.iff_exists 𝒜 K).mp hK
  have heq : J.colon ((Ideal.span ((↑) '' S) : Ideal A) : Set A) =
      ⨅ s : S, J.colon ({(s.val : A)} : Set A) := by
    rw [Ideal.colon_span]; ext x
    rw [Submodule.mem_colon, Ideal.mem_iInf]
    simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
      Submodule.mem_colon_singleton]
    exact ⟨fun hx ⟨⟨a, ha⟩, haS⟩ ↦ hx a ⟨ha, haS⟩,
      fun hx a ⟨ha, haS⟩ ↦ hx ⟨⟨a, ha⟩, haS⟩⟩
  rw [heq]
  exact Ideal.IsHomogeneous.iInf fun s ↦ colon_singleton_of_isRightCancelAdd hJ s.val.property

/-- **Homogeneity of ideal saturations.** Over a right-cancellative additive grading monoid, the
saturation `J.idealSaturation K` of any two homogeneous ideals `J, K : Ideal A` is homogeneous. -/
theorem Ideal.IsHomogeneous.idealSaturation {J K : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    (hK : K.IsHomogeneous 𝒜) :
    (J.idealSaturation K).IsHomogeneous 𝒜 := by
  rw [Ideal.idealSaturation_def]
  exact Ideal.IsHomogeneous.iSup fun n ↦ hJ.colon (hK.pow n)

/-- Principal saturation `J.elemSaturation h` of homogeneous `J` at homogeneous `h` is
homogeneous. -/
theorem Ideal.IsHomogeneous.elemSaturation {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) {h : A}
    (hh : SetLike.IsHomogeneousElem 𝒜 h) :
    (J.elemSaturation h).IsHomogeneous 𝒜 := by
  rw [Ideal.elemSaturation_def]
  exact hJ.idealSaturation
    (Ideal.homogeneous_span 𝒜 {h} fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ hh)

namespace HomogeneousIdeal

/-- Bundled homogeneous colon ideal `(J :_𝒜 K)` of two homogeneous ideals `J, K`. -/
def colon (J K : HomogeneousIdeal 𝒜) : HomogeneousIdeal 𝒜 :=
  ⟨J.toIdeal.colon (K.toIdeal : Set A), J.isHomogeneous.colon K.isHomogeneous⟩

/-- Definitional expansion of `HomogeneousIdeal.colon`. -/
theorem colon_def (J K : HomogeneousIdeal 𝒜) :
    J.colon K = ⟨J.toIdeal.colon (K.toIdeal : Set A), J.isHomogeneous.colon K.isHomogeneous⟩ := rfl

/-- Underlying ideal of the homogeneous colon ideal `J.colon K`. -/
@[simp, grind =]
theorem toIdeal_colon (J K : HomogeneousIdeal 𝒜) :
    (J.colon K).toIdeal = J.toIdeal.colon (K.toIdeal : Set A) := rfl

/-- Membership characterization for the homogeneous colon ideal `J.colon K`. -/
@[grind =]
theorem mem_colon_iff {J K : HomogeneousIdeal 𝒜} {x : A} :
    x ∈ J.colon K ↔ ∀ y ∈ K, x * y ∈ J := Ideal.mem_colon_set_iff

/-- **Residuation adjunction on `HomogeneousIdeal 𝒜`**: `L * K ≤ J ↔ L ≤ J.colon K`. -/
theorem mul_le_iff_le_colon {J K L : HomogeneousIdeal 𝒜} : L * K ≤ J ↔ L ≤ J.colon K :=
  Ideal.le_colon_set_iff.symm

/-- Dividing a homogeneous ideal `J` by `⊤` leaves `J` unchanged. -/
@[simp, grind =]
theorem colon_top (J : HomogeneousIdeal 𝒜) : J.colon ⊤ = J := ext (Ideal.colon_set_top J.toIdeal)

/-- Dividing `⊤` by any homogeneous ideal `K` yields `⊤`. -/
@[simp, grind =]
theorem top_colon (K : HomogeneousIdeal 𝒜) : (⊤ : HomogeneousIdeal 𝒜).colon K = ⊤ :=
  ext Submodule.top_colon

/-- Dividing a homogeneous ideal `J` by itself yields `⊤`. -/
@[simp, grind =]
theorem colon_self (J : HomogeneousIdeal 𝒜) : J.colon J = ⊤ := ext (Ideal.colon_set_self J.toIdeal)

/-- Colon ideals distribute over binary infima in the first argument. -/
@[simp, grind =]
theorem inf_colon (J₁ J₂ K : HomogeneousIdeal 𝒜) :
    (J₁ ⊓ J₂).colon K = J₁.colon K ⊓ J₂.colon K := ext Submodule.inf_colon

/-- Colon ideals convert binary suprema in the second argument into binary infima. -/
@[simp, grind =]
theorem colon_sup (J K₁ K₂ : HomogeneousIdeal 𝒜) :
    J.colon (K₁ ⊔ K₂) = J.colon K₁ ⊓ J.colon K₂ :=
  ext (Ideal.colon_set_sup J.toIdeal K₁.toIdeal K₂.toIdeal)

/-- Colon by a product `K * L` equals iterated colon `(J.colon K).colon L`. -/
@[simp, grind =]
theorem colon_mul (J K L : HomogeneousIdeal 𝒜) : J.colon (K * L) = (J.colon K).colon L :=
  ext (Ideal.colon_set_mul J.toIdeal K.toIdeal L.toIdeal)

/-- Bundled homogeneous ideal saturation `(J :_𝒜 K^∞)` of `J` with respect to `K`. -/
def saturation (J K : HomogeneousIdeal 𝒜) : HomogeneousIdeal 𝒜 :=
  ⟨J.toIdeal.idealSaturation K.toIdeal, J.isHomogeneous.idealSaturation K.isHomogeneous⟩

/-- Definitional expansion of `HomogeneousIdeal.saturation`. -/
theorem saturation_def (J K : HomogeneousIdeal 𝒜) :
    J.saturation K =
      ⟨J.toIdeal.idealSaturation K.toIdeal, J.isHomogeneous.idealSaturation K.isHomogeneous⟩ := rfl

/-- Underlying ideal of the homogeneous saturation `J.saturation K`. -/
@[simp, grind =]
theorem toIdeal_saturation (J K : HomogeneousIdeal 𝒜) :
    (J.saturation K).toIdeal = J.toIdeal.idealSaturation K.toIdeal := rfl

/-- Membership characterization for the homogeneous saturation `J.saturation K`. -/
@[grind =]
theorem mem_saturation_iff {J K : HomogeneousIdeal 𝒜} {x : A} :
    x ∈ J.saturation K ↔ ∃ n : ℕ, x ∈ J.colon (K ^ n) := Ideal.mem_idealSaturation_iff

/-- Every homogeneous ideal `J` is contained in `J.saturation K`. -/
theorem le_saturation (J K : HomogeneousIdeal 𝒜) : J ≤ J.saturation K :=
  Ideal.le_idealSaturation J.toIdeal K.toIdeal

/-- The homogeneous colon ideal `J.colon K` is contained in `J.saturation K`. -/
theorem colon_le_saturation (J K : HomogeneousIdeal 𝒜) : J.colon K ≤ J.saturation K :=
  Ideal.colon_le_idealSaturation J.toIdeal K.toIdeal

/-- The homogeneous saturation `J.saturation K` equals `⨆ n : ℕ, J.colon (K ^ n)`. -/
theorem saturation_eq_iSup (J K : HomogeneousIdeal 𝒜) : J.saturation K = ⨆ n, J.colon (K ^ n) := by
  ext1; rw [toIdeal_saturation, Ideal.idealSaturation_def, toIdeal_iSup]; rfl

/-- Homogeneous saturation distributes over binary infima in the first argument. -/
@[simp, grind =]
theorem inf_saturation (J₁ J₂ K : HomogeneousIdeal 𝒜) :
    (J₁ ⊓ J₂).saturation K = J₁.saturation K ⊓ J₂.saturation K :=
  ext (Ideal.inf_idealSaturation J₁.toIdeal J₂.toIdeal K.toIdeal)

end HomogeneousIdeal

end HomogeneousColonAndSaturation

section IrrelevantSaturation

namespace HomogeneousIdeal

variable {ι σ A : Type*} [CommSemiring A] [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι]
  [CanonicallyOrderedAdd ι] [IsCancelAdd ι] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ι → σ} [GradedRing 𝒜]

/-- The irrelevant saturation `J^sat` of `J` with respect to `HomogeneousIdeal.irrelevant 𝒜`. -/
def irrelevantSaturation (J : HomogeneousIdeal 𝒜) : HomogeneousIdeal 𝒜 :=
  J.saturation (irrelevant 𝒜)

/-- Definitional expansion of `HomogeneousIdeal.irrelevantSaturation`. -/
theorem irrelevantSaturation_def (J : HomogeneousIdeal 𝒜) :
    J.irrelevantSaturation = J.saturation (irrelevant 𝒜) := rfl

/-- Underlying ideal of the irrelevant saturation `J.irrelevantSaturation`. -/
@[simp, grind =]
theorem toIdeal_irrelevantSaturation (J : HomogeneousIdeal 𝒜) :
    J.irrelevantSaturation.toIdeal = J.toIdeal.idealSaturation (irrelevant 𝒜).toIdeal := rfl

/-- Every homogeneous ideal `J` is contained in `J.irrelevantSaturation`. -/
theorem le_irrelevantSaturation (J : HomogeneousIdeal 𝒜) : J ≤ J.irrelevantSaturation :=
  le_saturation J (irrelevant 𝒜)

/-- When `(irrelevant 𝒜).toIdeal` is finitely generated, irrelevant saturation is idempotent. -/
theorem irrelevantSaturation_idem_of_fg (J : HomogeneousIdeal 𝒜)
    (hfg : (irrelevant 𝒜).toIdeal.FG) :
    J.irrelevantSaturation.irrelevantSaturation = J.irrelevantSaturation :=
  ext (Ideal.idealSaturation_idem_of_fg J.toIdeal hfg)

/-- Over a Noetherian commutative graded semiring, irrelevant saturation is idempotent. -/
@[simp, grind =]
theorem irrelevantSaturation_idem [IsNoetherianRing A] (J : HomogeneousIdeal 𝒜) :
    J.irrelevantSaturation.irrelevantSaturation = J.irrelevantSaturation :=
  J.irrelevantSaturation_idem_of_fg (IsNoetherian.noetherian _)

end HomogeneousIdeal

end IrrelevantSaturation

/-! ### Asymptotic high-degree equality characterization of irrelevant saturation -/

section AsymptoticDegreeEquality

namespace HomogeneousIdeal

variable {σ A : Type*} [CommSemiring A] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

private lemma proj_eq_zero_of_mem_irrelevant_pow {k i : ℕ} (hi : i < k) {y : A}
    (hy : y ∈ (irrelevant 𝒜).toIdeal ^ k) : GradedRing.proj 𝒜 i y = 0 := by
  classical
  induction k generalizing i y with
  | zero => omega
  | succ k ih =>
    rw [_root_.pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun u hu v hv ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [← DirectSum.sum_support_decompose 𝒜 v, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · exfalso
        exact DFinsupp.mem_support_iff.mp hj (Subtype.ext hv)
      · rw [GradedRing.proj_apply,
          DirectSum.coe_decompose_mul_of_right_mem 𝒜 i (SetLike.coe_mem _)]
        split_ifs with hji
        · rw [← GradedRing.proj_apply, ih (by omega) hu, zero_mul]
        · rfl
    · rw [map_add, hu, hv, add_zero]

/-- Over an `ℕ`-graded commutative semiring, inclusion in all degrees `n ≥ N` implies
`J.irrelevantSaturation ≤ K.irrelevantSaturation`. -/
theorem irrelevantSaturation_le_of_eventually_le {J K : HomogeneousIdeal 𝒜}
    (h : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x ∈ J → x ∈ K) :
    J.irrelevantSaturation ≤ K.irrelevantSaturation := by
  classical
  obtain ⟨N, hN⟩ := h
  rw [← toIdeal_le_toIdeal_iff, toIdeal_irrelevantSaturation, toIdeal_irrelevantSaturation]
  intro z hz
  rw [← DirectSum.sum_support_decompose 𝒜 z]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  obtain ⟨k, hk⟩ := Ideal.mem_idealSaturation_iff.mp (J.irrelevantSaturation.isHomogeneous i hz)
  refine Ideal.mem_idealSaturation_iff.mpr ⟨N + k, Ideal.mem_colon_set_iff.mpr fun y hy ↦ ?_⟩
  have hzy_J : (DirectSum.decompose 𝒜 z i : A) * y ∈ J.toIdeal :=
    Ideal.mem_colon_set_iff.mp hk y (Ideal.pow_le_pow_right (Nat.le_add_left k N) hy)
  rw [← DirectSum.sum_support_decompose 𝒜 y, Finset.mul_sum]
  refine Ideal.sum_mem _ fun m _ ↦ ?_
  rcases lt_or_ge m (N + k) with hm_lt | hm_ge
  · have hm0 : (DirectSum.decompose 𝒜 y m : A) = 0 := by
      rw [← GradedRing.proj_apply]; exact proj_eq_zero_of_mem_irrelevant_pow hm_lt hy
    rw [hm0, mul_zero]; exact K.toIdeal.zero_mem
  · have hprod_deg : (DirectSum.decompose 𝒜 z i : A) * (DirectSum.decompose 𝒜 y m : A) ∈
        𝒜 (i + m) := SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
    have hprod_J :
        (DirectSum.decompose 𝒜 z i : A) * (DirectSum.decompose 𝒜 y m : A) ∈ J := by
      rw [← HomogeneousIdeal.mem_iff,
        ← DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (SetLike.coe_mem _)]
      exact J.isHomogeneous (i + m) hzy_J
    exact hN (i + m) (by omega) _ hprod_deg hprod_J

/-- **Asymptotic degree equality implies equal irrelevant saturations** over any `ℕ`-graded
commutative semiring. -/
theorem irrelevantSaturation_eq_of_eventually_eq {J K : HomogeneousIdeal 𝒜}
    (h : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x ∈ J ↔ x ∈ K) :
    J.irrelevantSaturation = K.irrelevantSaturation :=
  let ⟨N, hN⟩ := h
  le_antisymm (irrelevantSaturation_le_of_eventually_le ⟨N, fun n hn x hx ↦ (hN n hn x hx).mp⟩)
    (irrelevantSaturation_le_of_eventually_le ⟨N, fun n hn x hx ↦ (hN n hn x hx).mpr⟩)

private lemma irrelevant_pow_mem_of_adjoin_eq_top {s : Finset A}
    (hs_pos : ∀ x ∈ s, ∃ i, 0 < i ∧ x ∈ 𝒜 i)
    (hadj : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M m : ℕ), M * D ≤ m →
      ∀ x ∈ 𝒜 m, x ∈ (irrelevant 𝒜).toIdeal ^ M := by
  classical
  choose! deg hdeg_pos hdeg_mem using hs_pos
  let D : ℕ := max 1 (s.sup deg)
  have hD_pos : 0 < D := by positivity
  have hdeg_le (g : A) (hg : g ∈ s) : deg g ≤ D :=
    (Finset.le_sup (f := deg) hg).trans (le_max_right 1 _)
  let φ : MvPolynomial s (𝒜 0) →ₐ[𝒜 0] A := MvPolynomial.aeval Subtype.val
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, Subtype.range_coe_subtype,
      Finset.setOfPred_mem]
    exact hadj
  have hmon (e : s →₀ ℕ) (r : 𝒜 0) :
      φ (MvPolynomial.monomial e r) ∈ 𝒜 (e.sum fun g k ↦ k * deg g.val) ∧
      φ (MvPolynomial.monomial e r) ∈ (irrelevant 𝒜).toIdeal ^ (e.sum fun _ k ↦ k) := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod_pow, map_prod]
    simp_rw [map_pow]
    have hterm (g : s) : φ (MvPolynomial.X g) ^ e g ∈ 𝒜 (e g * deg g.val) ∧
        φ (MvPolynomial.X g) ^ e g ∈ (irrelevant 𝒜).toIdeal ^ e g := by
      simp only [φ, MvPolynomial.aeval_X]
      refine ⟨?_, Ideal.pow_mem_pow
        (mem_irrelevant_of_mem 𝒜 (hdeg_pos g.val g.property) (hdeg_mem g.val g.property)) (e g)⟩
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded (e g) (hdeg_mem g.val g.property)
    have hprod (u : Finset s) :
        (∏ g ∈ u, φ (MvPolynomial.X g) ^ e g) ∈ 𝒜 (∑ g ∈ u, e g * deg g.val) ∧
        (∏ g ∈ u, φ (MvPolynomial.X g) ^ e g) ∈ (irrelevant 𝒜).toIdeal ^ (∑ g ∈ u, e g) := by
      induction u using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, _root_.pow_zero, Ideal.one_eq_top]
        exact ⟨SetLike.GradedOne.one_mem, Submodule.mem_top⟩
      | insert g u hgu ih =>
        rw [Finset.prod_insert hgu, Finset.sum_insert hgu, Finset.sum_insert hgu, pow_add]
        exact ⟨SetLike.GradedMul.mul_mem (hterm g).1 ih.1, Ideal.mul_mem_mul (hterm g).2 ih.2⟩
    have h1 : (e.sum fun g k ↦ k * deg g.val) = ∑ g : s, e g * deg g.val :=
      Finsupp.sum_fintype e _ fun _ ↦ zero_mul _
    have h2 : (e.sum fun _ k ↦ k) = ∑ g : s, e g := Finsupp.sum_fintype e _ fun _ ↦ rfl
    rw [h1, h2, SetLike.GradeZero.algebraMap_apply]
    refine ⟨?_, Ideal.mul_mem_left _ _ (hprod Finset.univ).2⟩
    simpa only [zero_add] using SetLike.GradedMul.mul_mem r.property (hprod Finset.univ).1
  refine ⟨D, hD_pos, fun M m hm x hxm ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hsurj x
  rw [← DirectSum.decompose_of_mem_same 𝒜 hxm, ← GradedRing.proj_apply,
    p.as_sum, map_sum, map_sum]
  refine Ideal.sum_mem _ fun e _ ↦ ?_
  obtain ⟨hdeg_e, hpow_e⟩ := hmon e (p.coeff e)
  rw [GradedRing.proj_apply]
  by_cases hem : (e.sum fun g k ↦ k * deg g.val) = m
  · rw [DirectSum.decompose_of_mem_same 𝒜 (hem ▸ hdeg_e)]
    have hsum_le : (e.sum fun g k ↦ k * deg g.val) ≤ (e.sum fun _ k ↦ k) * D := by
      rw [Finsupp.sum_mul]
      exact Finsupp.sum_le_sum fun g _ ↦ Nat.mul_le_mul_left (e g) (hdeg_le g.val g.property)
    exact Ideal.pow_le_pow_right
      (Nat.le_of_mul_le_mul_right (hm.trans (hem ▸ hsum_le)) hD_pos) hpow_e
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hdeg_e hem]; exact Submodule.zero_mem _

/-- Over a Noetherian `ℕ`-graded commutative semiring, if `J ≤ K.irrelevantSaturation`, then
`J ∩ 𝒜 n ⊆ K ∩ 𝒜 n` for all `n ≥ N` for some `N : ℕ`. -/
theorem eventually_le_of_le_irrelevantSaturation [IsNoetherianRing A]
    {J K : HomogeneousIdeal 𝒜} (h : J ≤ K.irrelevantSaturation) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x ∈ J → x ∈ K := by
  classical
  have hle : J.toIdeal ≤ K.toIdeal.idealSaturation (irrelevant 𝒜).toIdeal := h
  obtain ⟨F_irr, hF_irr⟩ := IsNoetherian.noetherian (irrelevant 𝒜).toIdeal
  let s_irr : Finset A := F_irr.biUnion fun f ↦
    ((DirectSum.decompose 𝒜 f).support.filter (0 < ·)).image
      fun n ↦ (DirectSum.decompose 𝒜 f n : A)
  have hs_irr_pos (x : A) (hx : x ∈ s_irr) : ∃ i, 0 < i ∧ x ∈ 𝒜 i := by
    simp only [s_irr, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨f, -, n, ⟨-, hn⟩, rfl⟩ := hx; exact ⟨n, hn, (DirectSum.decompose 𝒜 f n).property⟩
  have hs_irr_span : (irrelevant 𝒜).toIdeal ≤ Ideal.span (s_irr : Set A) := by
    rw [← hF_irr, Ideal.span_le]; intro f hf
    have hfI : f ∈ (irrelevant 𝒜).toIdeal := hF_irr ▸ Ideal.subset_span hf
    rw [← DirectSum.sum_support_decompose 𝒜 f]
    refine Ideal.sum_mem _ fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exfalso; exact DFinsupp.mem_support_iff.mp hn (Subtype.ext hfI)
    · refine Ideal.subset_span ?_
      simp only [s_irr, Finset.coe_biUnion, Finset.coe_image, Finset.coe_filter, Set.mem_iUnion,
        Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨f, hf, n, ⟨hn, hn_pos⟩, rfl⟩
  obtain ⟨D, _, hD⟩ := irrelevant_pow_mem_of_adjoin_eq_top hs_irr_pos
    (TauCeti.GradedAlgebra.adjoin_eq_top_of_irrelevant_le 𝒜 hs_irr_pos
      (hs_irr_span.trans le_sup_left))
  obtain ⟨F_J, hF_J⟩ := IsNoetherian.noetherian J.toIdeal
  let genJ : Finset (Σ c : ℕ, 𝒜 c) := F_J.biUnion fun f ↦
    (DirectSum.decompose 𝒜 f).support.attach.image fun n ↦ ⟨n.val, DirectSum.decompose 𝒜 f n.val⟩
  have hgenJ_mem (g : Σ c : ℕ, 𝒜 c) (hg : g ∈ genJ) : (g.2 : A) ∈ J.toIdeal := by
    simp only [genJ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and] at hg
    obtain ⟨f, hf, n, rfl⟩ := hg; exact J.isHomogeneous n.val (hF_J ▸ Ideal.subset_span hf)
  have hgenJ_span : J.toIdeal ≤ Ideal.span ((fun g : Σ c : ℕ, 𝒜 c ↦ (g.2 : A)) '' genJ) := by
    rw [← hF_J, Ideal.span_le]; intro f hf
    rw [← DirectSum.sum_support_decompose 𝒜 f]
    refine Ideal.sum_mem _ fun n hn ↦ Ideal.subset_span ⟨⟨n, DirectSum.decompose 𝒜 f n⟩, ?_, rfl⟩
    simp only [genJ, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
      true_and]
    exact ⟨f, hf, ⟨n, hn⟩, rfl⟩
  choose m_exp hm_exp using fun g : genJ ↦
    Ideal.mem_idealSaturation_iff.mp (hle (hgenJ_mem g.val g.property))
  let M : ℕ := genJ.attach.sup m_exp
  have hM_colon (g : genJ) :
      (g.val.2 : A) ∈ K.toIdeal.colon (((irrelevant 𝒜).toIdeal ^ M : Ideal A) : Set A) :=
    Ideal.monotone_colon_pow K.toIdeal _ (Finset.le_sup (Finset.mem_attach genJ g)) (hm_exp g)
  let C : ℕ := genJ.sup Sigma.fst
  refine ⟨C + M * D, fun n hn x hxn hxJ ↦ ?_⟩
  obtain ⟨r, coeff, elem, hsum⟩ := Submodule.mem_span_set'.mp (hgenJ_span hxJ)
  rw [← HomogeneousIdeal.mem_iff, ← DirectSum.decompose_of_mem_same 𝒜 hxn,
    ← GradedRing.proj_apply, ← hsum, map_sum]
  refine Ideal.sum_mem _ fun u _ ↦ ?_
  obtain ⟨g, hg_mem, hg_eq⟩ := (elem u).property
  change GradedRing.proj 𝒜 n (coeff u * (elem u).val) ∈ K.toIdeal
  rw [← hg_eq, GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_right_mem 𝒜 n g.2.property]
  split_ifs with hgn
  · have hdeg_C : g.1 ≤ C := Finset.le_sup (f := Sigma.fst) hg_mem
    have hcoeff_irr : (DirectSum.decompose 𝒜 (coeff u) (n - g.1) : A) ∈
        (irrelevant 𝒜).toIdeal ^ M := hD M (n - g.1) (by omega) _ (SetLike.coe_mem _)
    rw [mul_comm]
    exact Ideal.mem_colon_set_iff.mp (hM_colon ⟨g, hg_mem⟩) _ hcoeff_irr
  · exact K.toIdeal.zero_mem

/-- Over a Noetherian `ℕ`-graded commutative semiring, equal irrelevant saturations imply
degreewise equality for all `n ≥ N`. -/
theorem eventually_eq_of_irrelevantSaturation_eq [IsNoetherianRing A]
    {J K : HomogeneousIdeal 𝒜} (h : J.irrelevantSaturation = K.irrelevantSaturation) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x ∈ J ↔ x ∈ K := by
  obtain ⟨N₁, hN₁⟩ :=
    eventually_le_of_le_irrelevantSaturation (J.le_irrelevantSaturation.trans_eq h)
  obtain ⟨N₂, hN₂⟩ :=
    eventually_le_of_le_irrelevantSaturation (K.le_irrelevantSaturation.trans_eq h.symm)
  exact ⟨max N₁ N₂, fun n hn x hx ↦ ⟨hN₁ n ((le_max_left N₁ N₂).trans hn) x hx,
    hN₂ n ((le_max_right N₁ N₂).trans hn) x hx⟩⟩

/-- **Asymptotic degree characterization of irrelevant saturation** over Noetherian `ℕ`-graded
commutative semirings: `J.irrelevantSaturation = K.irrelevantSaturation` iff `J` and `K` agree in
all sufficiently large degrees. -/
theorem irrelevantSaturation_eq_iff [IsNoetherianRing A] {J K : HomogeneousIdeal 𝒜} :
    J.irrelevantSaturation = K.irrelevantSaturation ↔
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x ∈ J ↔ x ∈ K :=
  ⟨eventually_eq_of_irrelevantSaturation_eq, irrelevantSaturation_eq_of_eventually_eq⟩

end HomogeneousIdeal

end AsymptoticDegreeEquality

/-! ### Homogeneous primary ideals, homogeneous cores, and graded Lasker--Noether theory -/

section HomogeneousPrimaryDecomposition

variable {ι σ A : Type*} [CommRing A] [AddCommMonoid ι] [LinearOrder ι]
  [IsOrderedCancelAddMonoid ι] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ι → σ} [GradedRing 𝒜]

/-- **Homogeneous zero-divisor characterization of primary ideals.** Over a linearly ordered
cancellative additive commutative grading monoid, a homogeneous ideal `Q` is primary iff `Q ≠ ⊤`
and whenever homogeneous `a, b ∈ A` satisfy `a * b ∈ Q` and `a ∉ Q`, `b ^ m ∈ Q` for some
`m : ℕ`. -/
theorem Ideal.IsHomogeneous.isPrimary_iff {Q : Ideal A} (hQ : Q.IsHomogeneous 𝒜) :
    Q.IsPrimary ↔ Q ≠ ⊤ ∧
      ∀ {a b : A}, SetLike.IsHomogeneousElem 𝒜 a → SetLike.IsHomogeneousElem 𝒜 b →
        a * b ∈ Q → a ∉ Q → ∃ m : ℕ, b ^ m ∈ Q := by
  refine ⟨fun hprim ↦ ⟨hprim.ne_top, fun _ _ hab ha ↦
    Ideal.mem_radical_iff.mp (((Ideal.isPrimary_iff.mp hprim).2 hab).resolve_left ha)⟩, ?_⟩
  rintro ⟨hne, hhom⟩
  classical
  refine Ideal.isPrimary_iff.mpr ⟨hne, fun {x y} hxy ↦ ?_⟩
  rw [or_iff_not_imp_left]
  intro hx
  suffices ∀ (n : ℕ) (x y : A), (DirectSum.decompose 𝒜 y).support.card = n →
      x * y ∈ Q → x ∉ Q → y ∈ Q.radical from this _ x y rfl hxy hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y hcard hxy hx
  by_cases hemp : (DirectSum.decompose 𝒜 y).support = ∅
  · have hy0 : y = 0 := by rw [← DirectSum.sum_support_decompose 𝒜 y, hemp, Finset.sum_empty]
    exact hy0 ▸ Q.radical.zero_mem
  have hy_nonempty : (DirectSum.decompose 𝒜 y).support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp hemp
  let j₀ := (DirectSum.decompose 𝒜 y).support.min' hy_nonempty
  have hj₀_mem : j₀ ∈ (DirectSum.decompose 𝒜 y).support := Finset.min'_mem _ hy_nonempty
  let y₁ : A := DirectSum.decompose 𝒜 y j₀
  let y₂ : A := y - y₁
  have hsupp_y₂ : (DirectSum.decompose 𝒜 y₂).support =
      (DirectSum.decompose 𝒜 y).support.erase j₀ := by
    have hy_add : y = y₂ + y₁ := (sub_add_cancel y y₁).symm
    ext j
    have hdec : DirectSum.decompose 𝒜 y j =
        DirectSum.decompose 𝒜 y₂ j + DirectSum.decompose 𝒜 y₁ j := by
      conv_lhs => rw [hy_add]
      rw [DirectSum.decompose_add, DirectSum.add_apply]
    rw [DFinsupp.mem_support_iff, Finset.mem_erase, DFinsupp.mem_support_iff]
    by_cases hj : j = j₀
    · rw [hj] at hdec ⊢
      have hy₁_eq : DirectSum.decompose 𝒜 y₁ j₀ = DirectSum.decompose 𝒜 y j₀ := by
        change DirectSum.decompose 𝒜 ((DirectSum.decompose 𝒜 y j₀ : 𝒜 j₀) : A) j₀ = _
        rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
      have h0 : DirectSum.decompose 𝒜 y₂ j₀ = 0 := by
        have h1 : (DirectSum.decompose 𝒜 y₂ j₀ : A) + (DirectSum.decompose 𝒜 y j₀ : A) =
            0 + (DirectSum.decompose 𝒜 y j₀ : A) := by
          have h2 : (DirectSum.decompose 𝒜 y₂ j₀ : A) + (DirectSum.decompose 𝒜 y₁ j₀ : A) =
              (DirectSum.decompose 𝒜 y j₀ : A) := (congrArg Subtype.val hdec).symm
          rw [congrArg Subtype.val hy₁_eq] at h2
          rwa [zero_add]
        exact Subtype.ext (add_right_cancel h1)
      rw [h0]; simp only [ne_eq, not_true_eq_false, false_and]
    · have hy₁_eq : DirectSum.decompose 𝒜 y₁ j = 0 := by
        change DirectSum.decompose 𝒜 ((DirectSum.decompose 𝒜 y j₀ : 𝒜 j₀) : A) j = 0
        rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ hj]
      rw [hdec, hy₁_eq, add_zero]; simp only [hj, ne_eq, not_false_eq_true, true_and]
  have hcard_lt : (DirectSum.decompose 𝒜 y₂).support.card < n := by
    rw [← hcard, hsupp_y₂]; exact Finset.card_erase_lt_of_mem hj₀_mem
  have hx_nonempty : {i ∈ (DirectSum.decompose 𝒜 x).support |
      (DirectSum.decompose 𝒜 x i : A) ∉ Q}.Nonempty := by
    rw [Finset.filter_nonempty_iff]; contrapose! hx
    rw [← DirectSum.sum_support_decompose 𝒜 x]; exact Ideal.sum_mem _ hx
  let set₁ :=
    {i ∈ (DirectSum.decompose 𝒜 x).support | (DirectSum.decompose 𝒜 x i : A) ∉ Q}
  let i₀ := set₁.min' hx_nonempty
  have hi₀_mem : i₀ ∈ set₁ := Finset.min'_mem set₁ hx_nonempty
  have hi₀_notMem : (DirectSum.decompose 𝒜 x i₀ : A) ∉ Q :=
    (Finset.mem_filter.mp hi₀_mem).2
  have hprod_mem : (DirectSum.decompose 𝒜 x i₀ : A) * y₁ ∈ Q := by
    have hprojQ : (DirectSum.decompose 𝒜 (x * y) (i₀ + j₀) : A) ∈ Q := hQ (i₀ + j₀) hxy
    set antidiag :=
      {z ∈ (DirectSum.decompose 𝒜 x).support ×ˢ (DirectSum.decompose 𝒜 y).support |
        z.1 + z.2 = i₀ + j₀}
    have hmem_anti : (i₀, j₀) ∈ antidiag := by
      simp only [antidiag, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(Finset.mem_filter.mp hi₀_mem).1, hj₀_mem⟩, trivial⟩
    have heq : (DirectSum.decompose 𝒜 (x * y) (i₀ + j₀) : A) =
        (DirectSum.decompose 𝒜 x i₀ : A) * y₁ +
          ∑ ij ∈ antidiag.erase (i₀, j₀),
            (DirectSum.decompose 𝒜 x ij.1 : A) * (DirectSum.decompose 𝒜 y ij.2 : A) := by
      rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply 𝒜]
      exact (Finset.add_sum_erase _ _ hmem_anti).symm
    rw [eq_sub_of_add_eq heq.symm]
    refine Q.sub_mem hprojQ (Ideal.sum_mem _ fun z hz ↦ ?_)
    rcases z with ⟨i, j⟩
    simp only [antidiag, Finset.mem_erase, Finset.mem_filter, Finset.mem_product] at hz
    rcases hz with ⟨hne, ⟨hi_supp, hj_supp⟩, hsum⟩
    have hi_lt : i < i₀ := by
      rcases eq_or_lt_of_le (Finset.min'_le _ j hj_supp) with hj_eq | hj_lt
      · exact absurd (Prod.ext (add_right_cancel (hj_eq ▸ hsum)) hj_eq.symm) hne
      · exact lt_of_add_lt_add_right (hsum.trans_lt (add_lt_add_right hj_lt i₀))
    have hi_in_Q : (DirectSum.decompose 𝒜 x i : A) ∈ Q := by
      by_contra hiQ
      exact not_le_of_gt hi_lt (Finset.min'_le set₁ i (Finset.mem_filter.mpr ⟨hi_supp, hiQ⟩))
    exact Q.mul_mem_right _ hi_in_Q
  obtain ⟨m, hm⟩ := hhom ⟨i₀, SetLike.coe_mem _⟩ ⟨j₀, SetLike.coe_mem _⟩ hprod_mem hi₀_notMem
  have hex : ∃ k : ℕ, x * y₁ ^ k ∈ Q := ⟨m, Q.mul_mem_left x hm⟩
  let k₀ := Nat.find hex
  have hk₀_spec : x * y₁ ^ k₀ ∈ Q := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 ↦
    hx (by simpa only [h0, _root_.pow_zero, mul_one] using hk₀_spec)
  let k := k₀ - 1
  have hk_succ : x * y₁ ^ k * y₁ ∈ Q := by
    have hk_eq : k + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
    simpa only [mul_assoc, ← _root_.pow_succ, hk_eq] using hk₀_spec
  have hxy₂ : (x * y₁ ^ k) * y₂ ∈ Q := by
    have heq : (x * y₁ ^ k) * y₂ = y₁ ^ k * (x * y) - x * y₁ ^ k * y₁ := by simp only [y₂]; ring
    exact heq ▸ Q.sub_mem (Q.mul_mem_left _ hxy) hk_succ
  rw [show y = y₁ + y₂ by simp only [y₂, add_sub_cancel]]
  exact Q.radical.add_mem (Ideal.mem_radical_iff.mpr ⟨m, hm⟩)
    (ih _ hcard_lt (x * y₁ ^ k) y₂ rfl hxy₂ (Nat.find_min hex (Nat.sub_one_lt_of_lt hk₀_pos)))

/-- Passing to the homogeneous core commutes with taking the ideal radical. -/
theorem Ideal.toIdeal_homogeneousCore_radical (L : Ideal A) :
    (L.homogeneousCore 𝒜).toIdeal.radical = (L.radical.homogeneousCore 𝒜).toIdeal := by
  refine le_antisymm (((Ideal.homogeneousCore.gc 𝒜).le_iff_le).mp
    (show ((L.homogeneousCore 𝒜).radical).toIdeal ≤ L.radical from
      Ideal.radical_mono (L.toIdeal_homogeneousCore_le 𝒜))) (Ideal.span_le.mpr ?_)
  rintro x ⟨⟨x, ⟨i, hi⟩⟩, hx_rad, rfl⟩
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hx_rad
  exact Ideal.mem_radical_iff.mpr
    ⟨m, Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨m • i, SetLike.pow_mem_graded m hi⟩ hm⟩

/-- Bundled identity commuting `HomogeneousIdeal.radical` with `Ideal.homogeneousCore`. -/
@[simp, grind =]
theorem Ideal.homogeneousCore_radical (L : Ideal A) :
    (L.homogeneousCore 𝒜).radical = L.radical.homogeneousCore 𝒜 :=
  HomogeneousIdeal.ext L.toIdeal_homogeneousCore_radical

/-- The homogeneous core `(Q.homogeneousCore 𝒜).toIdeal` of any primary ideal `Q` is primary. -/
theorem Ideal.IsPrimary.homogeneousCore {Q : Ideal A} (hQ : Q.IsPrimary) :
    (Q.homogeneousCore 𝒜).toIdeal.IsPrimary := by
  rw [(Q.homogeneousCore 𝒜).isHomogeneous.isPrimary_iff]
  refine ⟨ne_top_of_le_ne_top hQ.ne_top (Q.toIdeal_homogeneousCore_le 𝒜),
    fun {a b} ha ⟨j, hj⟩ hab ha_notMem ↦ ?_⟩
  have haQ : a ∉ Q := fun h ↦ ha_notMem (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ha h)
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp
    (((Ideal.isPrimary_iff.mp hQ).2 (Q.toIdeal_homogeneousCore_le 𝒜 hab)).resolve_left haQ)
  refine ⟨m, ?_⟩
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
    ⟨m • j, SetLike.pow_mem_graded m hj⟩ hm

/-- The homogeneous core of any `P`-primary ideal is `(P.homogeneousCore 𝒜).toIdeal`-primary. -/
theorem Ideal.IsPPrimary.homogeneousCore {Q P : Ideal A} (hQ : Q.IsPPrimary P) :
    (Q.homogeneousCore 𝒜).toIdeal.IsPPrimary (P.homogeneousCore 𝒜).toIdeal := by
  rw [Ideal.isPPrimary_iff]
  exact ⟨hQ.isPrimary.homogeneousCore,
    Q.toIdeal_homogeneousCore_radical.trans (hQ.radical_eq ▸ rfl)⟩

/-- Every minimal prime `P ∈ J.minimalPrimes` over a homogeneous ideal `J` is homogeneous. -/
theorem Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes {J P : Ideal A}
    (hJ : J.IsHomogeneous 𝒜) (hP : P ∈ J.minimalPrimes) :
    P.IsHomogeneous 𝒜 := by
  have hP_prime : P.IsPrime := hP.isPrime
  have hJ_le : J ≤ (P.homogeneousCore 𝒜).toIdeal :=
    hJ.toIdeal_homogeneousCore_eq_self.symm.trans_le (Ideal.homogeneousCore_mono 𝒜 hP.le)
  exact (Ideal.IsHomogeneous.iff_eq 𝒜 P).mpr (le_antisymm (P.toIdeal_homogeneousCore_le 𝒜)
    (hP.2 ⟨hP_prime.homogeneousCore, hJ_le⟩ (P.toIdeal_homogeneousCore_le 𝒜)))

/-- **Graded Lasker--Noether minimal primary decomposition.** Over a Noetherian graded commutative
ring graded by a linearly ordered cancellative monoid, every homogeneous ideal `J` admits a minimal
primary decomposition `t : Finset (Ideal A)` in which every component `Q ∈ t` is homogeneous. -/
theorem Ideal.IsHomogeneous.exists_homogeneous_isMinimalPrimaryDecomposition
    [IsNoetherianRing A] {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) :
    ∃ t : Finset (Ideal A), J.IsMinimalPrimaryDecomposition t ∧
      ∀ Q ∈ t, Q.IsHomogeneous 𝒜 := by
  classical
  obtain ⟨s, hs_inf, hs_prim⟩ := Ideal.exists_primary_decomposition J
  let s' : Finset (Ideal A) := s.image fun Q ↦ (Q.homogeneousCore 𝒜).toIdeal
  have hs'_hom (Q : Ideal A) (hQ : Q ∈ s') : Q.IsHomogeneous 𝒜 := by
    obtain ⟨Q₀, -, rfl⟩ := Finset.mem_image.mp hQ
    exact (Q₀.homogeneousCore 𝒜).isHomogeneous
  have hs'_prim ⦃Q : Ideal A⦄ (hQ : Q ∈ s') : Q.IsPrimary := by
    obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQ; exact (hs_prim hQ₀).homogeneousCore
  have hs'_inf : s'.inf id = J := le_antisymm
    (hs_inf ▸ Finset.le_inf fun Q₀ hQ₀ ↦
      (Finset.inf_le (Finset.mem_image_of_mem _ hQ₀)).trans (Q₀.toIdeal_homogeneousCore_le 𝒜))
    (Finset.le_inf fun Q hQ ↦ by
      obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQ
      exact hJ.toIdeal_homogeneousCore_eq_self.symm.trans_le
        (Ideal.homogeneousCore_mono 𝒜 (hs_inf.symm.trans_le (Finset.inf_le hQ₀))))
  let u : Finset (Ideal A) :=
    (s'.image fun Q ↦ {I ∈ s' | I.radical = Q.radical}).image fun c ↦ c.inf id
  have hu_hom (Q : Ideal A) (hQ : Q ∈ u) : Q.IsHomogeneous 𝒜 := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.inf_eq_iInf]
    exact Ideal.IsHomogeneous.iInf₂ fun I hI ↦ hs'_hom I (Finset.mem_of_mem_filter I hI)
  have hu_inf : u.inf id = J := by
    rw [← hs'_inf]; ext x
    simp only [u, Finset.inf_image, Function.comp_def, id_eq, Submodule.mem_finsetInf,
      Finset.mem_filter]
    exact ⟨fun hx Q hQ ↦ hx Q hQ Q ⟨hQ, rfl⟩, fun hx _ _ I ⟨hIs, _⟩ ↦ hx I hIs⟩
  have hu_prim ⦃Q : Ideal A⦄ (hQ : Q ∈ u) : Q.IsPrimary := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hc
    refine Ideal.isPrimary_finsetInf (i := Q₀) (Finset.mem_filter.mpr ⟨hQ₀, rfl⟩)
      (fun I hI ↦ hs'_prim (Finset.mem_of_mem_filter I hI)) ?_
    exact fun _ hI ↦ (Finset.mem_filter.mp hI).2
  have hu_dist : (u : Set (Ideal A)).Pairwise (Function.onFun (· ≠ ·) Ideal.radical) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne hrad
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    obtain ⟨I₂, hI₂, rfl⟩ := Finset.mem_image.mp hc₂
    have hr (I₀ : Ideal A) (hI₀ : I₀ ∈ s') :
        ({I ∈ s' | I.radical = I₀.radical}.inf id).radical = I₀.radical :=
      Ideal.radical_finset_inf (s := {I ∈ s' | I.radical = I₀.radical}) (f := id) (i := I₀)
        (Finset.mem_filter.mpr ⟨hI₀, rfl⟩) fun _ hI ↦ (Finset.mem_filter.mp hI).2
    have heq : I₁.radical = I₂.radical :=
      (hr I₁ hI₁).symm.trans (hrad.trans (hr I₂ hI₂))
    exact hne (by simp only [heq])
  obtain ⟨t, htu, ht_inf, ht_min⟩ := Submodule.decomposition_erase_inf hu_inf
  refine ⟨t, Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr
    ⟨ht_inf, fun _ hQ ↦ hu_prim (htu hQ), hu_dist.mono htu, ht_min⟩, ?_⟩
  exact fun Q hQ ↦ hu_hom Q (htu hQ)

/-- Over a Noetherian graded commutative ring, every `P ∈ J.associatedPrimes` of a homogeneous
ideal `J` is homogeneous. -/
theorem Ideal.IsHomogeneous.isHomogeneous_of_mem_associatedPrimes
    [IsNoetherianRing A] {J P : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    (hP : P ∈ J.associatedPrimes) :
    P.IsHomogeneous 𝒜 := by
  obtain ⟨t, ht, hthom⟩ := hJ.exists_homogeneous_isMinimalPrimaryDecomposition
  rw [← Ideal.image_radical_eq_associatedPrimes_ideal ht] at hP
  obtain ⟨Q, hQt, rfl⟩ := hP
  exact (hthom Q hQt).radical

/-- Over a Noetherian graded commutative ring, every `P ∈ associatedPrimes A (A ⧸ J)` for a
homogeneous ideal `J` is homogeneous. -/
theorem Ideal.IsHomogeneous.isHomogeneous_of_mem_associatedPrimes_quotient
    [IsNoetherianRing A] {J P : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    (hP : P ∈ associatedPrimes A (A ⧸ J)) :
    P.IsHomogeneous 𝒜 :=
  hJ.isHomogeneous_of_mem_associatedPrimes
    ((Ideal.ideal_associatedPrimes_eq_quotient J).symm ▸ hP)

end HomogeneousPrimaryDecomposition

section IrrelevantPrimaryFiltering

variable {σ A : Type*} [CommRing A] [IsNoetherianRing A]
  [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- **Primary-decomposition formula for irrelevant saturation.** Over a Noetherian `ℕ`-graded
commutative ring, for any ideal `J` and any minimal primary decomposition `t : Finset (Ideal A)`
of `J`, saturating `J` with respect to the irrelevant ideal removes precisely those primary
components `Q ∈ t` whose radical contains `𝒜₊`. -/
theorem Ideal.irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition
    {J : Ideal A} {t : Finset (Ideal A)} (ht : J.IsMinimalPrimaryDecomposition t) :
    J.idealSaturation (HomogeneousIdeal.irrelevant 𝒜).toIdeal =
      ⨅ (Q ∈ t) (_ : ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Q.radical), Q := by
  classical
  let Apos : Ideal A := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  have hfg : Apos.FG := IsNoetherian.noetherian Apos
  have hdist (u : Finset (Ideal A)) :
      (u.inf id).idealSaturation Apos = u.inf (fun Q ↦ Q.idealSaturation Apos) := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.inf_empty, Ideal.top_idealSaturation]
    | insert _ _ _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, id_eq, Ideal.inf_idealSaturation, ih]
  calc J.idealSaturation Apos
      = (t.inf id).idealSaturation Apos := by rw [ht.inf_eq]
    _ = t.inf (fun Q ↦ Q.idealSaturation Apos) := hdist t
    _ = t.inf (fun Q ↦ if ¬ Apos ≤ Q.radical then id Q else ⊤) := by
        refine Finset.inf_congr rfl fun Q hQ ↦ ?_
        by_cases hle : Apos ≤ Q.radical
        · rw [ite_eq_right_iff.mpr fun hnot ↦ absurd hle hnot]
          exact (Ideal.idealSaturation_eq_top_iff_le_radical_of_fg hfg).mpr hle
        · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
          exact Ideal.IsPPrimary.idealSaturation_eq_self_of_not_le_radical
            ⟨ht.primary hQ, rfl⟩ hle
    _ = (t.filter (fun Q ↦ ¬ Apos ≤ Q.radical)).inf id := by
        rw [Finset.inf_ite, Finset.inf_top, inf_top_eq]
    _ = ⨅ (Q ∈ t) (_ : ¬ Apos ≤ Q.radical), Q := by
        rw [Finset.inf_eq_iInf]; simp only [Finset.mem_filter, iInf_and, id_eq]

/-- **Bundled homogeneous primary-decomposition formula for irrelevant saturation.** -/
theorem HomogeneousIdeal.toIdeal_irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition
    {J : HomogeneousIdeal 𝒜} {t : Finset (Ideal A)}
    (ht : J.toIdeal.IsMinimalPrimaryDecomposition t) :
    J.irrelevantSaturation.toIdeal =
      ⨅ (Q ∈ t) (_ : ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Q.radical), Q :=
  Ideal.irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition ht

/-- **Homogeneous `Finset.filter` primary-decomposition formula for irrelevant saturation**: for
homogeneous `J` with minimal primary decomposition `t`,
`(HomogeneousIdeal.irrelevantSaturation ⟨J, hJ⟩).toIdeal` equals
`⨅ Q ∈ t.filter (fun Q ↦ ¬ 𝒜₊ ≤ Q.radical), Q`. -/
theorem Ideal.IsHomogeneous.irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition
    {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) {t : Finset (Ideal A)}
    [DecidablePred fun Q : Ideal A ↦ ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Q.radical]
    (ht : J.IsMinimalPrimaryDecomposition t) :
    (HomogeneousIdeal.irrelevantSaturation ⟨J, hJ⟩).toIdeal =
      ⨅ Q ∈ t.filter
        (fun Q ↦ ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Q.radical), Q := by
  rw [HomogeneousIdeal.toIdeal_irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition ht]
  simp only [Finset.mem_filter, iInf_and]

end IrrelevantPrimaryFiltering

/-! ### Concrete polynomial non-vacuity and non-tautology witnesses -/

section PolynomialWitnesses

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma irrelevant_mvPoly_eq_span_range_X (σ R : Type*) [CommSemiring R] :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R)).toIdeal =
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) := by
  refine le_antisymm ?_ ?_
  · rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi p hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hp1 : p ∈ MvPolynomial.homogeneousSubmodule σ R 1 ^ (k + 1) := by
      rw [MvPolynomial.homogeneousSubmodule_one_pow]; exact hp
    rw [_root_.pow_succ] at hp1
    refine Submodule.mul_induction_on hp1 (fun u _ v hv ↦ ?_) (fun _ _ hu hv ↦ add_mem hu hv)
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hv
    have hv_id : v ∈ Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) := by
      induction hv using Submodule.span_induction with
      | mem _ hx => exact Ideal.subset_span hx
      | zero => exact zero_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | smul r _ _ ha => rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha
    exact Ideal.mul_mem_left _ u hv_id
  · rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (MvPolynomial.isHomogeneous_X R a)

/-- Bundled homogeneous ideal `(X₀^2)` in `MvPolynomial (Fin 1) ℚ`. -/
noncomputable def HomogeneousIdeal.mvPolySq :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) :=
  ⟨Ideal.span {MvPolynomial.X 0 ^ 2}, Ideal.homogeneous_span _ _ fun _ hx ↦
    Set.mem_singleton_iff.mp hx ▸ ⟨2, MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) 2⟩⟩

/-- Definitional expansion of `HomogeneousIdeal.mvPolySq`. -/
theorem HomogeneousIdeal.mvPolySq_def :
    HomogeneousIdeal.mvPolySq = ⟨Ideal.span {MvPolynomial.X (0 : Fin 1) ^ 2},
      Ideal.homogeneous_span _ _ fun _ hx ↦
        Set.mem_singleton_iff.mp hx ▸ ⟨2, MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) 2⟩⟩ := rfl

/-- Underlying ideal of `HomogeneousIdeal.mvPolySq`. -/
@[simp, grind =]
theorem HomogeneousIdeal.toIdeal_mvPolySq :
    HomogeneousIdeal.mvPolySq.toIdeal = Ideal.span {MvPolynomial.X (0 : Fin 1) ^ 2} := rfl

/-- Bundled homogeneous ideal `(X₀^3)` in `MvPolynomial (Fin 1) ℚ`. -/
noncomputable def HomogeneousIdeal.mvPolyCube :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) :=
  ⟨Ideal.span {MvPolynomial.X 0 ^ 3}, Ideal.homogeneous_span _ _ fun _ hx ↦
    Set.mem_singleton_iff.mp hx ▸ ⟨3, MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) 3⟩⟩

/-- Definitional expansion of `HomogeneousIdeal.mvPolyCube`. -/
theorem HomogeneousIdeal.mvPolyCube_def :
    HomogeneousIdeal.mvPolyCube = ⟨Ideal.span {MvPolynomial.X (0 : Fin 1) ^ 3},
      Ideal.homogeneous_span _ _ fun _ hx ↦
        Set.mem_singleton_iff.mp hx ▸ ⟨3, MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) 3⟩⟩ := rfl

/-- Underlying ideal of `HomogeneousIdeal.mvPolyCube`. -/
@[simp, grind =]
theorem HomogeneousIdeal.toIdeal_mvPolyCube :
    HomogeneousIdeal.mvPolyCube.toIdeal = Ideal.span {MvPolynomial.X (0 : Fin 1) ^ 3} := rfl

/-- Non-vacuity witness: the homogeneous ideals `(X₀^2)` and `(X₀^3)` in
`MvPolynomial (Fin 1) ℚ` are distinct. -/
theorem HomogeneousIdeal.mvPolySq_ne_mvPolyCube :
    HomogeneousIdeal.mvPolySq ≠ HomogeneousIdeal.mvPolyCube := by
  intro heq
  have hx2 : MvPolynomial.X (0 : Fin 1) ^ 2 ∈ HomogeneousIdeal.mvPolyCube.toIdeal := by
    rw [← heq, toIdeal_mvPolySq]; exact Ideal.mem_span_singleton_self _
  rw [toIdeal_mvPolyCube, Ideal.mem_span_singleton] at hx2
  obtain ⟨q, hq⟩ := hx2
  let φ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun _ ↦ Polynomial.X)
  have hcoeff := congrArg (fun p ↦ (φ p).coeff 2) hq
  simp only [φ, map_pow, map_mul, MvPolynomial.aeval_X, Polynomial.coeff_X_pow, ↓reduceIte,
    Polynomial.coeff_X_pow_mul'] at hcoeff
  norm_num at hcoeff

/-- Non-vacuity witness for asymptotic degree equality: `(X₀^2)` and `(X₀^3)` in
`MvPolynomial (Fin 1) ℚ` have identical irrelevant saturation `⊤` while being distinct. -/
theorem HomogeneousIdeal.irrelevantSaturation_mvPolySq_eq_irrelevantSaturation_mvPolyCube :
    HomogeneousIdeal.mvPolySq.irrelevantSaturation = ⊤ ∧
      HomogeneousIdeal.mvPolyCube.irrelevantSaturation = ⊤ := by
  have hfg : (HomogeneousIdeal.irrelevant
      (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).toIdeal.FG := IsNoetherian.noetherian _
  have htop (k : ℕ) : (Ideal.span {MvPolynomial.X (0 : Fin 1) ^ k}).idealSaturation
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).toIdeal = ⊤ := by
    rw [Ideal.idealSaturation_eq_top_iff_le_radical_of_fg hfg, irrelevant_mvPoly_eq_span_range_X,
      Ideal.span_le]
    rintro _ ⟨b, rfl⟩; rw [Subsingleton.elim b 0]
    exact Ideal.mem_radical_iff.mpr ⟨k, Ideal.mem_span_singleton_self _⟩
  exact ⟨HomogeneousIdeal.toIdeal_eq_top.mp (htop 2),
    HomogeneousIdeal.toIdeal_eq_top.mp (htop 3)⟩

/-- The monomial ideal `Ideal.embIdeal = (X₀^2, X₀ X₁)` in `MvPolynomial (Fin 2) ℚ` is
homogeneous with respect to the standard total-degree grading. -/
theorem Ideal.isHomogeneous_embIdeal :
    Ideal.embIdeal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) := by
  rw [Ideal.embIdeal_def]
  refine Ideal.homogeneous_span _ _ ?_
  rintro p (rfl | rfl)
  · exact ⟨2, MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2⟩
  · exact ⟨1 + 1, (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).mul
      (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))⟩

private lemma irrelevant_mvPoly_fin_two_le_radical_compEmb₁ :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).toIdeal ≤
      Ideal.compEmb₁.radical := by
  rw [irrelevant_mvPoly_eq_span_range_X, Ideal.span_le]
  rintro _ ⟨b, rfl⟩
  fin_cases b
  · refine Ideal.mem_radical_iff.mpr ⟨2, ?_⟩
    exact Ideal.compEmb₁_def ▸ Ideal.subset_span (Set.mem_insert _ _)
  · exact Ideal.le_radical (Ideal.compEmb₁_def ▸
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma not_irrelevant_mvPoly_fin_two_le_radical_compIso :
    ¬ (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).toIdeal ≤
      Ideal.compIso.radical := by
  intro hle
  have hx1_irr : MvPolynomial.X (1 : Fin 2) ∈
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
      (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (hle hx1_irr)
  rw [Ideal.compIso_def, Ideal.mem_span_singleton] at hm
  obtain ⟨q, hq⟩ := hm
  let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (Fin.cons 0 (fun _ ↦ 1))
  have hev := congrArg ev hq
  simp only [ev, map_pow, map_mul, MvPolynomial.aeval_X, Fin.cons_one, Fin.cons_zero,
    one_pow, zero_mul] at hev
  exact one_ne_zero hev

/-- Concrete graded primary-decomposition witness in `ℚ[X₀, X₁]`: saturating `Ideal.embIdeal`
with respect to `𝒜₊` discards the embedded `(X₀, X₁)`-primary component `Ideal.compEmb₁` and
recovers the isolated component `Ideal.compIso = (X₀)`. -/
theorem Ideal.irrelevantSaturation_embIdeal_eq_compIso :
    Ideal.embIdeal.idealSaturation
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).toIdeal =
      Ideal.compIso := by
  classical
  change (HomogeneousIdeal.irrelevantSaturation
      ⟨Ideal.embIdeal, Ideal.isHomogeneous_embIdeal⟩).toIdeal =
    Ideal.compIso
  rw [Ideal.isHomogeneous_embIdeal.irrelevantSaturation_eq_biInf_of_isMinimalPrimaryDecomposition
    Ideal.isMinimalPrimaryDecomposition_embIdeal_fst]
  rw [show ({Ideal.compIso, Ideal.compEmb₁} : Finset (Ideal (MvPolynomial (Fin 2) ℚ))).filter
      (fun Q ↦ ¬ (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).toIdeal ≤ Q.radical) = {Ideal.compIso} by
    ext Q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hQ, hnotle⟩ ↦ hQ.elim id fun h ↦
      absurd (h ▸ irrelevant_mvPoly_fin_two_le_radical_compEmb₁) hnotle,
      fun h ↦ ⟨Or.inl h, h ▸ not_irrelevant_mvPoly_fin_two_le_radical_compIso⟩⟩,
    Finset.iInf_singleton]

/-- Strict chain `Ideal.embIdeal < Ideal.embIdeal.idealSaturation 𝒜₊ < ⊤` in `ℚ[X₀, X₁]`,
witnessing that irrelevant saturation strictly enlarges a homogeneous ideal with an embedded
irrelevant primary component without collapsing it to `⊤`. -/
theorem Ideal.strict_chain_irrelevantSaturation_embIdeal :
    Ideal.embIdeal < Ideal.embIdeal.idealSaturation
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).toIdeal ∧
      Ideal.embIdeal.idealSaturation (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).toIdeal < ⊤ := by
  rw [Ideal.irrelevantSaturation_embIdeal_eq_compIso]
  refine ⟨lt_of_le_of_ne ?_ ?_,
    lt_top_iff_ne_top.mpr Ideal.isIsolatedComponent_embIdeal_compIso.isPrimary.ne_top⟩
  · rw [Ideal.embIdeal_eq_compIso_inf_compEmb₁]; exact inf_le_left
  · intro heq
    have hx0 : MvPolynomial.X (0 : Fin 2) ∈ Ideal.embIdeal := by
      rw [heq, Ideal.compIso_def]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.embIdeal_def, Ideal.mem_span_pair] at hx0
    obtain ⟨a, b, hab⟩ := hx0
    let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval (Fin.cons Polynomial.X (fun _ ↦ 0))
    have hφ := congrArg (fun p ↦ (φ p).coeff 1) hab
    simp only [φ, map_add, map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero, Fin.cons_one,
      mul_zero, add_zero, Polynomial.coeff_mul_X_pow', Polynomial.coeff_X_one] at hφ
    norm_num at hφ

end PolynomialWitnesses
