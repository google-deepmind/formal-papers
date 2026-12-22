module

public import PaperLib.Analysis.BanachAlgebra.StableRank
public import PaperLib.LinearAlgebra.GeneralLinearGroup.GeneralElementary
public import Mathlib.RingTheory.KrullDimension.Polynomial

import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.LinearAlgebra.Unimodular

/-!
# Bass Stable Rank, Surjective Lifting, $\mathrm{GE}_2$-Rings, and Bass's Krull Dimension Bound

Building on `Ring.HasStableRange d R` (`PaperLib.RingTheory.UnimodularRow.BassStableRange`) and
the $\mathbb{N}_\infty$-valued invariant `Ring.bassStableRank R`
(`PaperLib.Analysis.BanachAlgebra.StableRank`), this module establishes quotient and
surjective-lifting characterizations on unimodular rows and special linear groups, develops Cohn's
class `Ring.IsGE2Ring` of commutative $\mathrm{GE}_2$-rings together with McGovern's
proper-quotient theorem for stable rank at most $2$, and proves Bass's Krull Dimension Stable Range
Theorem for commutative Noetherian rings:

1. **Stable unimodular rows (`namespace Module` and `namespace Ring`)**:
   `Module.IsStableUnimodularRow R r` and `Ring.hasStableRange_iff_forall_isStableUnimodularRow`.
2. **Order, infimum, quotient, and Jacobson laws for `Ring.bassStableRank` (`namespace Ring`)**:
   `Ring.bassStableRank_le_natCast_iff`, `Ring.bassStableRank_eq_zero_iff`,
   `Ring.one_le_bassStableRank_of_nontrivial`, `Ring.bassStableRank_eq_one_iff_hasStableRange`,
   `Ring.bassStableRank_eq_natCast_iff_of_pos`, `Ring.bassStableRank_eq_sInf_range_natCast`,
   `Ring.bassStableRank_eq_sInf_pos`, quotient monotonicity (`Ring.bassStableRank_of_surjective`,
   `Ring.bassStableRank_quotient_le`), and Jacobson-radical invariance
   (`Ring.bassStableRank_quotient_eq_of_le_jacobson`, `Ring.bassStableRank_quotient_jacobson`).
3. **Unimodular row and $\mathrm{SL}_n$ surjective lifting characterizations**:
   `Ring.UnimodularRow`, `Ring.UnimodularRow.map`,
   `Ring.bassStableRank_le_iff_forall_surjective_unimodularRowMap`,
   `Ring.bassStableRank_le_one_iff_forall_surjective_unitsMap`,
   `Matrix.SpecialLinearGroup.isStableUnimodularRow_three_iff_forall_lift`,
   `Matrix.SpecialLinearGroup.map_surjective_of_hasStableRange_two`, and
   `Ring.bassStableRank_le_two_tfae`.
4. **$\mathrm{GE}_2$-rings and McGovern's theorem (`namespace Ring`)**:
   `Ring.IsGE2Ring`, `Ring.isGE2Ring_iff_generalElementarySubgroup_eq_top`, instances for
   `Ring.HasStableRange 1` and `EuclideanDomain`, surjective/quotient closure under
   `Ring.HasStableRange 2`, and McGovern's theorem
   `Ring.bassStableRank_le_two_of_proper_quotient_jacobson`.
5. **Bass's Krull Dimension Stable Range Theorem (`namespace Ring` and `namespace Polynomial`)**:
   `Ring.hasStableRange_succ_of_ringKrullDim_le`, `Ring.bassStableRank_le_of_ringKrullDim_le`,
   `Polynomial.ringKrullDim_int`, `Polynomial.hasStableRange_three_int`, and
   `Polynomial.bassStableRank_int_le_three` (alongside `Ring.bassStableRank_rat` and
   `Ring.bassStableRank_int` re-exported from `PaperLib.Analysis.BanachAlgebra.StableRank`).

## Main declarations

- `Module.IsStableUnimodularRow`, `Module.isStableUnimodularRow_def`,
  `Module.isStableUnimodularRow_iff`, `Ring.hasStableRange_iff_forall_isStableUnimodularRow`.
- `Ring.bassStableRank_le_natCast_iff`, `Ring.bassStableRank_le_one_iff`,
  `Ring.bassStableRank_le_two_iff`, `Ring.bassStableRank_le_three_iff`,
  `Ring.bassStableRank_eq_zero_iff`, `Ring.one_le_bassStableRank_of_nontrivial`,
  `Ring.bassStableRank_eq_one_iff_hasStableRange`, `Ring.bassStableRank_eq_natCast_iff_of_pos`,
  `Ring.bassStableRank_eq_sInf_range_natCast`, `Ring.bassStableRank_eq_sInf_pos`,
  `Ring.bassStableRank_of_surjective`, `Ring.bassStableRank_quotient_le`,
  `Ring.bassStableRank_quotient_eq_of_le_jacobson`, `Ring.bassStableRank_quotient_jacobson`,
  `Ring.bassStableRank_congr`.
- `Ring.UnimodularRow`, `Ring.UnimodularRow.map`,
  `Ring.UnimodularRow.map_surjective_of_hasStableRange`,
  `Ring.hasStableRange_iff_forall_surjective_unimodularRowMap`,
  `Ring.hasStableRange_iff_forall_ideal_lift_isUnimodular`,
  `Ring.bassStableRank_le_iff_forall_surjective_unimodularRowMap`,
  `Ring.bassStableRank_le_iff_forall_ideal_lift_isUnimodular`,
  `Ring.bassStableRank_le_one_iff_forall_surjective_unitsMap`.
- `Matrix.SpecialLinearGroup.isStableUnimodularRow_three_iff_forall_lift`,
  `Matrix.SpecialLinearGroup.isStableUnimodularRow_three_iff_forall_lift_row`,
  `Matrix.SpecialLinearGroup.map_surjective_of_hasStableRange_two`,
  `Ring.bassStableRank_le_two_tfae`, `Ring.bassStableRank_le_two_iff_forall_surjective_sl2Map`,
  `Ring.bassStableRank_le_two_iff_forall_surjective_slnMap`,
  `Ring.hasStableRange_two_iff_forall_surjective_sl2Map`.
- `Ring.IsGE2Ring`, `Ring.isGE2Ring_iff`, `Ring.isGE2Ring_iff_generalElementarySubgroup_eq_top`,
  `Ring.IsGE2Ring.of_hasStableRange_one`, `Ring.IsGE2Ring.of_euclideanDomain`,
  `Ring.IsGE2Ring.of_surjective_of_hasStableRange_two`, `Ring.IsGE2Ring.quotient`,
  `Ring.isGE2Ring_rat`, `Ring.isGE2Ring_int`,
  `Ring.hasStableRange_two_of_forall_quotient_ne_bot_ne_top`,
  `Ring.bassStableRank_le_two_of_proper_quotient_jacobson`,
  `Ring.bassStableRank_le_two_of_proper_quotient_jacobson_eq_one`.
- `Ring.ringKrullDim_quotient_span_singleton_le_of_notMem_minimalPrimes`,
  `Ring.hasStableRange_succ_of_ringKrullDim_le`, `Ring.bassStableRank_le_of_ringKrullDim_le`,
  `Polynomial.ringKrullDim_int`, `Polynomial.hasStableRange_three_int`,
  `Polynomial.bassStableRank_int_le_three`.

## References

* Luc Guyot, *The stable rank of $\mathbb{Z}[x]$ is $3$*, arXiv:2111.02965 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

private lemma det_eq_one_of_mem_elementarySubgroup {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {g : Matrix.GeneralLinearGroup ι R} (hg : g ∈ TauCeti.elementarySubgroup ι R) :
    Matrix.GeneralLinearGroup.det g = 1 :=
  TauCeti.elementarySubgroup_le_iff
    (H := (Matrix.GeneralLinearGroup.det (n := ι) (R := R)).ker).mpr
    (fun _ _ hij c ↦ TauCeti.det_transvectionUnit hij c) hg

/-! ### 1. Stable unimodular rows -/

namespace Module

/-- Over a commutative semiring $R$, a row $r : \mathrm{Fin}\,(n + 1) \to R$ is a **stable
unimodular row** if there exist scalars $s : \mathrm{Fin}\,n \to R$ such that the shortened row
$i \mapsto r_i + s_i r_n$ is unimodular over $R$. -/
def IsStableUnimodularRow (R : Type*) [CommSemiring R] {n : ℕ} (r : Fin (n + 1) → R) : Prop :=
  ∃ s : Fin n → R, Module.IsUnimodular R (fun i ↦ r i.castSucc + s i * r (Fin.last n))

/-- Definitional unfolding of `Module.IsStableUnimodularRow`. -/
theorem isStableUnimodularRow_def (R : Type*) [CommSemiring R] {n : ℕ} (r : Fin (n + 1) → R) :
    IsStableUnimodularRow R r =
      ∃ s : Fin n → R, Module.IsUnimodular R (fun i ↦ r i.castSucc + s i * r (Fin.last n)) :=
  rfl

/-- Existential characterization of `Module.IsStableUnimodularRow`. -/
@[simp, grind =]
theorem isStableUnimodularRow_iff {R : Type*} [CommSemiring R] {n : ℕ} {r : Fin (n + 1) → R} :
    IsStableUnimodularRow R r ↔
      ∃ s : Fin n → R, Module.IsUnimodular R (fun i ↦ r i.castSucc + s i * r (Fin.last n)) :=
  Iff.rfl

/-- Every stable row $r : \mathrm{Fin}\,(n + 1) \to R$ over a commutative semiring $R$ is itself
unimodular over $R$. -/
theorem IsStableUnimodularRow.isUnimodular {R : Type*} [CommSemiring R] {n : ℕ}
    {r : Fin (n + 1) → R} (hr : IsStableUnimodularRow R r) :
    Module.IsUnimodular R r := by
  obtain ⟨s, hs⟩ := hr
  obtain ⟨u, hu⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hs
  refine Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr
    ⟨Fin.snoc (α := fun _ ↦ R) u (∑ i : Fin n, u i * s i), ?_⟩
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  calc (∑ i : Fin n, r i.castSucc * u i) + r (Fin.last n) * ∑ i : Fin n, u i * s i
      = ∑ i : Fin n, (r i.castSucc + s i * r (Fin.last n)) * u i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 1 := hu

end Module

namespace Ring

/-- Over a commutative semiring $R$, `Ring.HasStableRange n R` holds if and only if every unimodular
row $r : \mathrm{Fin}\,(n + 1) \to R$ is stable (`Module.IsStableUnimodularRow R r`). -/
theorem hasStableRange_iff_forall_isStableUnimodularRow {R : Type*} [CommSemiring R] {n : ℕ} :
    HasStableRange n R ↔
      ∀ r : Fin (n + 1) → R, Module.IsUnimodular R r → Module.IsStableUnimodularRow R r := by
  rw [hasStableRange_iff]
  constructor
  · intro h r hr
    obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hr
    have hdot :
        (fun i : Fin n ↦ w i.castSucc) ⬝ᵥ (fun i : Fin n ↦ r i.castSucc) +
          w (Fin.last n) * r (Fin.last n) = 1 := by
      rw [dotProduct_comm] at hw
      simpa [dotProduct, Fin.sum_univ_castSucc] using hw
    obtain ⟨s, u, hu⟩ :=
      h (fun i ↦ r i.castSucc) (fun i ↦ w i.castSucc) (r (Fin.last n)) (w (Fin.last n)) hdot
    exact ⟨s, Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨u, by rwa [dotProduct_comm]⟩⟩
  · intro h a x b z hab
    let r : Fin (n + 1) → R := Fin.snoc (α := fun _ ↦ R) a b
    have hr : Module.IsUnimodular R r := by
      refine Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr
        ⟨Fin.snoc (α := fun _ ↦ R) x z, ?_⟩
      rw [dotProduct_comm]
      simpa [r, dotProduct, Fin.sum_univ_castSucc] using hab
    obtain ⟨s, hs⟩ := h r hr
    obtain ⟨u, hu⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hs
    refine ⟨s, u, ?_⟩
    rw [dotProduct_comm]
    simpa [r, Fin.snoc_castSucc, Fin.snoc_last] using hu

/-! ### 2. Order, infimum, quotient, and Jacobson laws for `Ring.bassStableRank` -/

section BassStableRank

private lemma enat_le_iff_forall_le_natCast {x y : ℕ∞} :
    x ≤ y ↔ ∀ d : ℕ, y ≤ (d : ℕ∞) → x ≤ (d : ℕ∞) := by
  refine ⟨fun hxy _ hyd ↦ hxy.trans hyd, fun h ↦ ?_⟩
  cases y with
  | top => exact le_top
  | coe d => exact h d le_rfl

private lemma enat_eq_of_forall_le_natCast_iff {x y : ℕ∞}
    (h : ∀ d : ℕ, x ≤ (d : ℕ∞) ↔ y ≤ (d : ℕ∞)) : x = y :=
  le_antisymm (enat_le_iff_forall_le_natCast.mpr fun d ↦ (h d).mpr)
    (enat_le_iff_forall_le_natCast.mpr fun d ↦ (h d).mp)

/-- Threshold characterization of `Ring.bassStableRank`: for any semiring $R$ and
$d \in \mathbb{N}$, $\mathrm{sr}(R) \le d$ in `ℕ∞` iff `Ring.HasStableRange d R`. -/
@[simp, grind =]
theorem bassStableRank_le_natCast_iff {R : Type*} [Semiring R] {d : ℕ} :
    bassStableRank R ≤ (d : ℕ∞) ↔ HasStableRange d R :=
  bassStableRank_le_iff

/-- Over any semiring $R$, $\mathrm{sr}(R) \le 1$ iff `Ring.HasStableRange 1 R`. -/
theorem bassStableRank_le_one_iff {R : Type*} [Semiring R] :
    bassStableRank R ≤ 1 ↔ HasStableRange 1 R := by
  simpa using bassStableRank_le_natCast_iff (R := R) (d := 1)

/-- Over any semiring $R$, $\mathrm{sr}(R) \le 2$ iff `Ring.HasStableRange 2 R`. -/
theorem bassStableRank_le_two_iff {R : Type*} [Semiring R] :
    bassStableRank R ≤ 2 ↔ HasStableRange 2 R := by
  simpa using bassStableRank_le_natCast_iff (R := R) (d := 2)

/-- Over any semiring $R$, $\mathrm{sr}(R) \le 3$ iff `Ring.HasStableRange 3 R`. -/
theorem bassStableRank_le_three_iff {R : Type*} [Semiring R] :
    bassStableRank R ≤ 3 ↔ HasStableRange 3 R := by
  simpa using bassStableRank_le_natCast_iff (R := R) (d := 3)

/-- Boundary characterization at $0$: $\mathrm{sr}(R) = 0$ iff `Subsingleton R`. -/
@[simp]
theorem bassStableRank_eq_zero_iff {R : Type*} [Semiring R] :
    bassStableRank R = 0 ↔ Subsingleton R := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl,
    bassStableRank_le_natCast_iff, hasStableRange_zero_iff]

/-- Every nontrivial semiring $R$ satisfies $1 \le \mathrm{sr}(R)$. -/
theorem one_le_bassStableRank_of_nontrivial (R : Type*) [Semiring R] [Nontrivial R] :
    1 ≤ bassStableRank R := by
  refine enat_le_iff_forall_le_natCast.mpr fun d hd ↦ ?_
  have hsr : HasStableRange d R := bassStableRank_le_natCast_iff.mp hd
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    obtain rfl : d = 0 := by omega
    exact not_subsingleton R (hasStableRange_zero_iff.mp hsr)
  exact_mod_cast hd_pos

/-- Over a nontrivial semiring $R$, $\mathrm{sr}(R) = 1$ iff `Ring.HasStableRange 1 R`. -/
theorem bassStableRank_eq_one_iff_hasStableRange {R : Type*} [Semiring R] [Nontrivial R] :
    bassStableRank R = 1 ↔ HasStableRange 1 R := by
  rw [le_antisymm_iff, and_iff_left (one_le_bassStableRank_of_nontrivial R),
    bassStableRank_le_one_iff]

/-- Exact finite-value characterization for $d \ge 1$: $\mathrm{sr}(R) = d$ iff
`Ring.HasStableRange d R` holds and `Ring.HasStableRange (d - 1) R` fails. -/
theorem bassStableRank_eq_natCast_iff_of_pos {R : Type*} [Semiring R] {d : ℕ} (hd : 1 ≤ d) :
    bassStableRank R = (d : ℕ∞) ↔ HasStableRange d R ∧ ¬ HasStableRange (d - 1) R := by
  rw [bassStableRank_eq_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h (d - 1) (by omega), fun hprev m hm hsr ↦ ?_⟩
  exact hprev (@HasStableRange.mono R _ m (d - 1) (by omega) hsr)

/-- Image-infimum representation of `Ring.bassStableRank R` as
`sInf ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | Ring.HasStableRange d R})`. -/
theorem bassStableRank_eq_sInf_range_natCast (R : Type*) [Semiring R] :
    bassStableRank R = sInf ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | HasStableRange d R}) := by
  refine enat_eq_of_forall_le_natCast_iff fun d ↦ ?_
  rw [bassStableRank_le_natCast_iff]
  refine ⟨fun hd ↦ sInf_le ⟨d, hd, rfl⟩, fun hle ↦ ?_⟩
  by_contra hnd
  have hge : ((d + 1 : ℕ) : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | HasStableRange k R}) := by
    refine le_sInf ?_
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr <| by
      by_contra hlt
      exact hnd (@HasStableRange.mono R _ k d (by omega) hk)
  have hbad : d + 1 ≤ d := Nat.cast_le.mp (hge.trans hle)
  omega

/-- Over a nontrivial commutative ring $R$, `Ring.bassStableRank R` equals the infimum over positive
integers $n > 0$ such that every unimodular row of length $n + 1$ is stable. -/
theorem bassStableRank_eq_sInf_pos (R : Type*) [CommRing R] [Nontrivial R] :
    bassStableRank R =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {n : ℕ | 0 < n ∧ ∀ r : Fin (n + 1) → R,
          Module.IsUnimodular R r → Module.IsStableUnimodularRow R r}) := by
  rw [bassStableRank_eq_sInf_range_natCast]
  congr 2
  ext n
  simp only [Set.mem_ofPred_eq, hasStableRange_iff_forall_isStableUnimodularRow]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  by_contra hn0
  obtain rfl : n = 0 := by omega
  exact not_subsingleton R
    (hasStableRange_zero_iff.mp (hasStableRange_iff_forall_isStableUnimodularRow.mpr h))

/-- Surjective ring homomorphisms do not increase Bass stable rank: if $f : R \twoheadrightarrow S$
is surjective, then $\mathrm{sr}(S) \le \mathrm{sr}(R)$. -/
theorem bassStableRank_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    bassStableRank S ≤ bassStableRank R := by
  refine enat_le_iff_forall_le_natCast.mpr fun d hd ↦ ?_
  have : HasStableRange d R := bassStableRank_le_natCast_iff.mp hd
  have : HasStableRange d S := HasStableRange.of_surjective f hf
  exact bassStableRank_le_natCast_iff.mpr inferInstance

/-- Quotient monotonicity of Bass stable rank: for any two-sided ideal $I$ of a ring $R$,
$\mathrm{sr}(R \mathbin{/\!\!} I) \le \mathrm{sr}(R)$. -/
theorem bassStableRank_quotient_le {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    bassStableRank (R ⧸ I) ≤ bassStableRank R :=
  bassStableRank_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Quotienting by any two-sided ideal $I \le \mathcal{J}(R)$ preserves `Ring.HasStableRange d`. -/
theorem hasStableRange_quotient_iff_of_le_jacobson {R : Type*} [Ring R] {I : Ideal R}
    [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) (d : ℕ) :
    HasStableRange d (R ⧸ I) ↔ HasStableRange d R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦
    HasStableRange.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective⟩
  have : HasStableRange d (R ⧸ Ring.jacobson R) :=
    HasStableRange.of_surjective (Ideal.Quotient.factor hI) (Ideal.Quotient.factor_surjective hI)
  exact (hasStableRange_quotient_jacobson_iff d).mp inferInstance

/-- **Jacobson-radical invariance of Bass stable rank**: for any ring $R$ and two-sided ideal
$I \le \mathcal{J}(R)$, $\mathrm{sr}(R \mathbin{/\!\!} I) = \mathrm{sr}(R)$. -/
theorem bassStableRank_quotient_eq_of_le_jacobson {R : Type*} [Ring R] {I : Ideal R}
    [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) :
    bassStableRank (R ⧸ I) = bassStableRank R :=
  enat_eq_of_forall_le_natCast_iff fun d ↦ by
    rw [bassStableRank_le_natCast_iff, bassStableRank_le_natCast_iff,
      hasStableRange_quotient_iff_of_le_jacobson hI]

/-- For any ring $R$, $\mathrm{sr}(R \mathbin{/\!\!} \mathcal{J}(R)) = \mathrm{sr}(R)$. -/
theorem bassStableRank_quotient_jacobson (R : Type*) [Ring R] :
    bassStableRank (R ⧸ Ring.jacobson R) = bassStableRank R :=
  bassStableRank_quotient_eq_of_le_jacobson le_rfl

/-- Semiring-isomorphic semirings have equal Bass stable rank. -/
theorem bassStableRank_congr {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    bassStableRank R = bassStableRank S :=
  enat_eq_of_forall_le_natCast_iff fun d ↦ by
    rw [bassStableRank_le_natCast_iff, bassStableRank_le_natCast_iff, hasStableRange_congr d e]

end BassStableRank

/-! ### 3. Unimodular row and $\mathrm{SL}_n$ surjective lifting characterizations -/

section UnimodularRowLifting

/-- The bundled carrier $\mathrm{Um}_n(R)$ of unimodular rows $r : \mathrm{Fin}\,n \to R$ over a
commutative semiring $R$. -/
abbrev UnimodularRow (n : ℕ) (R : Type*) [CommSemiring R] : Type _ :=
  {r : Fin n → R // Module.IsUnimodular R r}

/-- Entrywise pushforward $f_* : \mathrm{Um}_n(R) \to \mathrm{Um}_n(S)$ of unimodular rows along a
homomorphism $f : R \to+* S$ of commutative semirings. -/
def UnimodularRow.map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (r : UnimodularRow n R) : UnimodularRow n S :=
  ⟨f ∘ r.val, Matrix.isRightUnimodularRow_iff_isUnimodular.mp
    ((Matrix.isRightUnimodularRow_iff_isUnimodular.mpr r.property).map f)⟩

/-- Definitional unfolding of `Ring.UnimodularRow.map`. -/
theorem UnimodularRow.map_def {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (r : UnimodularRow n R) :
    UnimodularRow.map f r =
      ⟨f ∘ r.val, Matrix.isRightUnimodularRow_iff_isUnimodular.mp
        ((Matrix.isRightUnimodularRow_iff_isUnimodular.mpr r.property).map f)⟩ :=
  rfl

/-- Underlying row vector of `Ring.UnimodularRow.map f r`. -/
theorem UnimodularRow.val_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (r : UnimodularRow n R) :
    (UnimodularRow.map f r).val = f ∘ r.val :=
  rfl

/-- Coordinate evaluation of `Ring.UnimodularRow.map f r`. -/
@[simp, grind =]
theorem UnimodularRow.val_map_apply {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (r : UnimodularRow n R) (i : Fin n) :
    (UnimodularRow.map f r).val i = f (r.val i) :=
  rfl

/-- Identity functoriality of `Ring.UnimodularRow.map`. -/
@[simp]
theorem UnimodularRow.map_id {n : ℕ} {R : Type*} [CommSemiring R] (r : UnimodularRow n R) :
    UnimodularRow.map (RingHom.id R) r = r :=
  rfl

/-- Composition functoriality of `Ring.UnimodularRow.map`. -/
@[simp]
theorem UnimodularRow.map_comp {n : ℕ} {R S T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] (g : S →+* T) (f : R →+* S) (r : UnimodularRow n R) :
    UnimodularRow.map (g.comp f) r = UnimodularRow.map g (UnimodularRow.map f r) :=
  rfl

/-- Over commutative rings, if `Ring.HasStableRange n R` holds and $f : R \twoheadrightarrow S$ is
surjective, then `Ring.UnimodularRow.map f` is surjective. -/
theorem UnimodularRow.map_surjective_of_hasStableRange {n : ℕ} {R S : Type*} [CommRing R]
    [CommRing S] [HasStableRange n R] {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (UnimodularRow.map (n := n) f) := by
  rintro ⟨r', hr'⟩
  obtain ⟨x', hx'⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hr'
  choose a ha using fun i ↦ hf (r' i)
  choose x hx using fun i ↦ hf (x' i)
  let b : R := 1 - x ⬝ᵥ a
  have hfb : f b = 0 := by
    have hmap : f (x ⬝ᵥ a) = x' ⬝ᵥ r' := by simp only [dotProduct, map_sum, map_mul, hx, ha]
    rw [show f b = 1 - f (x ⬝ᵥ a) by simp [b], hmap, dotProduct_comm x' r', hx', sub_self]
  obtain ⟨y, u, hu⟩ :=
    (hasStableRange_iff_normalized.mp ‹HasStableRange n R›) a x b (add_sub_cancel _ _)
  have hunimod : Module.IsUnimodular R (fun i ↦ a i + y i * b) :=
    Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨u, by rwa [dotProduct_comm]⟩
  refine ⟨⟨fun i ↦ a i + y i * b, hunimod⟩, Subtype.ext ?_⟩
  ext i
  simp [ha i, hfb]

/-- Surjective-lifting characterization of `Ring.HasStableRange n R` over a commutative ring $R$. -/
theorem hasStableRange_iff_forall_surjective_unimodularRowMap {R : Type*} [CommRing R] {n : ℕ} :
    HasStableRange n R ↔
      ∀ I : Ideal R, Function.Surjective (UnimodularRow.map (n := n) (Ideal.Quotient.mk I)) := by
  refine ⟨fun _ I ↦ UnimodularRow.map_surjective_of_hasStableRange Ideal.Quotient.mk_surjective,
    fun hsurj ↦ hasStableRange_iff_normalized.mpr fun a x b hab ↦ ?_⟩
  let I : Ideal R := Ideal.span {b}
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hπb : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b)
  have hbar : Module.IsUnimodular (R ⧸ I) (π ∘ a) := by
    refine Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨π ∘ x, ?_⟩
    have h1 := congrArg π hab
    rw [map_add, map_one, hπb, add_zero] at h1
    rw [dotProduct_comm]
    simpa [dotProduct, map_sum] using h1
  obtain ⟨⟨r, hr⟩, heq⟩ := hsurj I ⟨π ∘ a, hbar⟩
  have hmem : ∀ i : Fin n, r i - a i ∈ I := fun i ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact congrArg (fun u : UnimodularRow n (R ⧸ I) ↦ u.val i) heq
  choose y hy using fun i ↦ Ideal.mem_span_singleton.mp (hmem i)
  obtain ⟨u, hu⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hr
  refine ⟨y, u, ?_⟩
  have hr_eq : (fun i ↦ a i + y i * b) = r := by ext i; linear_combination -(hy i)
  rw [hr_eq, dotProduct_comm]
  exact hu

/-- Unbundled unimodular-row lifting characterization of `Ring.HasStableRange n R`. -/
theorem hasStableRange_iff_forall_ideal_lift_isUnimodular {R : Type*} [CommRing R] {n : ℕ} :
    HasStableRange n R ↔
      ∀ (I : Ideal R) (v : Fin n → R ⧸ I), Module.IsUnimodular (R ⧸ I) v →
        ∃ r : Fin n → R, Module.IsUnimodular R r ∧ Ideal.Quotient.mk I ∘ r = v := by
  rw [hasStableRange_iff_forall_surjective_unimodularRowMap]
  refine forall_congr' fun I ↦ ⟨fun h v hv ↦ ?_, fun h ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨⟨r, hr⟩, heq⟩ := h ⟨v, hv⟩
    exact ⟨r, hr, congrArg Subtype.val heq⟩
  · obtain ⟨r, hr, heq⟩ := h v hv
    exact ⟨⟨r, hr⟩, Subtype.ext heq⟩

/-- **Unimodular-row lifting characterization of Bass stable rank**: over a commutative ring $R$,
$\mathrm{sr}(R) \le n$ iff $\mathrm{Um}_n(R) \to \mathrm{Um}_n(R \mathbin{/\!\!} I)$ is surjective
for every ideal $I$ of $R$. -/
theorem bassStableRank_le_iff_forall_surjective_unimodularRowMap {R : Type*} [CommRing R]
    {n : ℕ} :
    bassStableRank R ≤ (n : ℕ∞) ↔
      ∀ I : Ideal R, Function.Surjective (UnimodularRow.map (n := n) (Ideal.Quotient.mk I)) := by
  rw [bassStableRank_le_natCast_iff, hasStableRange_iff_forall_surjective_unimodularRowMap]

/-- Unbundled unimodular-row lifting characterization of $\mathrm{sr}(R) \le n$. -/
theorem bassStableRank_le_iff_forall_ideal_lift_isUnimodular {R : Type*} [CommRing R] {n : ℕ} :
    bassStableRank R ≤ (n : ℕ∞) ↔
      ∀ (I : Ideal R) (v : Fin n → R ⧸ I), Module.IsUnimodular (R ⧸ I) v →
        ∃ r : Fin n → R, Module.IsUnimodular R r ∧ Ideal.Quotient.mk I ∘ r = v := by
  rw [bassStableRank_le_natCast_iff, hasStableRange_iff_forall_ideal_lift_isUnimodular]

/-- **Unit-lifting characterization of $\mathrm{sr}(R) \le 1$**: over a commutative ring $R$,
$\mathrm{sr}(R) \le 1$ iff $R^\times \to (R \mathbin{/\!\!} I)^\times$ is surjective for every ideal
$I$ of $R$. -/
theorem bassStableRank_le_one_iff_forall_surjective_unitsMap {R : Type*} [CommRing R] :
    bassStableRank R ≤ 1 ↔
      ∀ I : Ideal R, Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom) := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl,
    bassStableRank_le_iff_forall_surjective_unimodularRowMap]
  refine forall_congr' fun I ↦ ⟨fun h u ↦ ?_, fun h ⟨v, hv⟩ ↦ ?_⟩
  · have hu : Module.IsUnimodular (R ⧸ I) ![(u : R ⧸ I)] :=
      Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨![(↑u⁻¹ : R ⧸ I)], by simp [dotProduct]⟩
    obtain ⟨⟨r, hr⟩, heq⟩ := h ⟨![(u : R ⧸ I)], hu⟩
    obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hr
    rw [dotProduct, Fin.sum_univ_one] at hw
    let rUnit : Rˣ := ⟨r 0, w 0, hw, mul_comm (r 0) (w 0) ▸ hw⟩
    refine ⟨rUnit, Units.ext ?_⟩
    simpa [rUnit] using congrArg (fun x : UnimodularRow 1 (R ⧸ I) ↦ x.val 0) heq
  · obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hv
    rw [dotProduct, Fin.sum_univ_one] at hw
    let vUnit : (R ⧸ I)ˣ := ⟨v 0, w 0, hw, mul_comm (v 0) (w 0) ▸ hw⟩
    obtain ⟨rUnit, hrUnit⟩ := h vUnit
    have hr : Module.IsUnimodular R ![(rUnit : R)] :=
      Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr
        ⟨![(↑rUnit⁻¹ : R)], by simp [dotProduct]⟩
    refine ⟨⟨![(rUnit : R)], hr⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i
    simpa [vUnit] using congrArg Units.val hrUnit

end UnimodularRowLifting

end Ring

/-! ### Row-$3$ $\mathrm{SL}_2$-lifting and $\mathrm{SL}_n$-surjectivity -/

namespace Matrix.SpecialLinearGroup

private lemma eq_transvection_mul_of_row_zero_eq {S : Type*} [CommRing S]
    (M N : Matrix.SpecialLinearGroup (Fin 2) S)
    (h0 : (M : Matrix (Fin 2) (Fin 2) S) 0 0 = (N : Matrix (Fin 2) (Fin 2) S) 0 0)
    (h1 : (M : Matrix (Fin 2) (Fin 2) S) 0 1 = (N : Matrix (Fin 2) (Fin 2) S) 0 1) :
    M = transvection (by decide : (1 : Fin 2) ≠ 0)
          ((M : Matrix (Fin 2) (Fin 2) S) 1 0 * (N : Matrix (Fin 2) (Fin 2) S) 1 1 -
            (M : Matrix (Fin 2) (Fin 2) S) 1 1 * (N : Matrix (Fin 2) (Fin 2) S) 1 0) * N := by
  have hdetM := M.prop
  rw [Matrix.det_fin_two] at hdetM
  have hdetN := N.prop
  rw [Matrix.det_fin_two] at hdetN
  have hprod : M * N⁻¹ = transvection (by decide : (1 : Fin 2) ≠ 0)
      ((M : Matrix (Fin 2) (Fin 2) S) 1 0 * (N : Matrix (Fin 2) (Fin 2) S) 1 1 -
        (M : Matrix (Fin 2) (Fin 2) S) 1 1 * (N : Matrix (Fin 2) (Fin 2) S) 1 0) := by
    apply Subtype.ext
    ext i j
    change ((M : Matrix (Fin 2) (Fin 2) S) * ((N⁻¹ : Matrix.SpecialLinearGroup (Fin 2) S) :
        Matrix (Fin 2) (Fin 2) S)) i j =
      ((1 : Matrix (Fin 2) (Fin 2) S) + Matrix.single (1 : Fin 2) (0 : Fin 2)
        ((M : Matrix (Fin 2) (Fin 2) S) 1 0 * (N : Matrix (Fin 2) (Fin 2) S) 1 1 -
          (M : Matrix (Fin 2) (Fin 2) S) 1 1 * (N : Matrix (Fin 2) (Fin 2) S) 1 0)) i j
    rw [SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    fin_cases i <;> fin_cases j
    · dsimp
      rw [h0, h1]
      linear_combination hdetN
    · dsimp
      rw [h0, h1]
      ring
    · dsimp
      ring
    · dsimp
      rw [← h0, ← h1]
      linear_combination hdetM
  rw [← hprod, mul_assoc, inv_mul_cancel, mul_one]

private lemma lift_sl2_of_isStableUnimodularRow {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) {a b c : R} (hfc : f c = 0)
    (hstab : Module.IsStableUnimodularRow R ![a, b, c])
    (A : Matrix.SpecialLinearGroup (Fin 2) S)
    (hA0 : (A : Matrix (Fin 2) (Fin 2) S) 0 0 = f a)
    (hA1 : (A : Matrix (Fin 2) (Fin 2) S) 0 1 = f b) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) R, map f B = A := by
  obtain ⟨s, hs⟩ := hstab
  obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hs
  rw [dotProduct, Fin.sum_univ_two] at hw
  have h0 : (![a, b, c] : Fin 3 → R) (0 : Fin 2).castSucc = a := rfl
  have h1 : (![a, b, c] : Fin 3 → R) (1 : Fin 2).castSucc = b := rfl
  have h2 : (![a, b, c] : Fin 3 → R) (Fin.last 2) = c := rfl
  rw [h0, h1, h2] at hw
  let B₀ : Matrix.SpecialLinearGroup (Fin 2) R :=
    ⟨Matrix.of ![![a + s 0 * c, b + s 1 * c], ![-w 1, w 0]], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination hw⟩
  have hB₀0 : (map f B₀ : Matrix (Fin 2) (Fin 2) S) 0 0 = f a := by
    change f (a + s 0 * c) = f a; simp [hfc]
  have hB₀1 : (map f B₀ : Matrix (Fin 2) (Fin 2) S) 0 1 = f b := by
    change f (b + s 1 * c) = f b; simp [hfc]
  have hfac := eq_transvection_mul_of_row_zero_eq A (map f B₀) (hA0.trans hB₀0.symm)
    (hA1.trans hB₀1.symm)
  obtain ⟨r, hr⟩ := hf
    ((A : Matrix (Fin 2) (Fin 2) S) 1 0 * (map f B₀ : Matrix (Fin 2) (Fin 2) S) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) S) 1 1 * (map f B₀ : Matrix (Fin 2) (Fin 2) S) 1 0)
  refine ⟨transvection (by decide : (1 : Fin 2) ≠ 0) r * B₀, ?_⟩
  rw [map_mul, hfac]
  congr 1
  ext i j
  rw [map_apply_coe, Matrix.map_apply, transvection_coe, transvection_coe]
  fin_cases i <;> fin_cases j <;> simp [hr]

/-- **Row-$3$ $\mathrm{SL}_2$-lifting lemma**: over a commutative ring $R$, a unimodular triple
$(a, b, c) \in \mathrm{Um}_3(R)$ is stable if and only if every $A \in \mathrm{SL}_2(R / Rc)$ with
$(0, 0)$-entry $\bar{a}$ and $(0, 1)$-entry $\bar{b}$ lifts to $\mathrm{SL}_2(R)$. -/
theorem isStableUnimodularRow_three_iff_forall_lift {R : Type*} [CommRing R] {a b c : R}
    (h : Module.IsUnimodular R ![a, b, c]) :
    Module.IsStableUnimodularRow R ![a, b, c] ↔
      ∀ A : Matrix.SpecialLinearGroup (Fin 2) (R ⧸ Ideal.span {c}),
        (A : Matrix (Fin 2) (Fin 2) (R ⧸ Ideal.span {c})) 0 0 =
          Ideal.Quotient.mk (Ideal.span {c}) a →
        (A : Matrix (Fin 2) (Fin 2) (R ⧸ Ideal.span {c})) 0 1 =
          Ideal.Quotient.mk (Ideal.span {c}) b →
        ∃ B : Matrix.SpecialLinearGroup (Fin 2) R,
          Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {c})) B = A := by
  let I : Ideal R := Ideal.span {c}
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hπc : π c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c)
  refine ⟨fun hstab A hA0 hA1 ↦
    lift_sl2_of_isStableUnimodularRow Ideal.Quotient.mk_surjective hπc hstab A hA0 hA1,
    fun hlift ↦ ?_⟩
  obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp h
  rw [dotProduct, Fin.sum_univ_three] at hw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hw
  have hbar : π a * π (w 0) + π b * π (w 1) = 1 := by
    simpa [map_add, map_mul, hπc] using congrArg π hw
  let A : Matrix.SpecialLinearGroup (Fin 2) (R ⧸ I) :=
    ⟨Matrix.of ![![π a, π b], ![-π (w 1), π (w 0)]], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination hbar⟩
  obtain ⟨B, hB⟩ := hlift A rfl rfl
  have hB0 : (B : Matrix (Fin 2) (Fin 2) R) 0 0 - a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (R ⧸ I) ↦
      (M : Matrix (Fin 2) (Fin 2) (R ⧸ I)) 0 0) hB
  have hB1 : (B : Matrix (Fin 2) (Fin 2) R) 0 1 - b ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (R ⧸ I) ↦
      (M : Matrix (Fin 2) (Fin 2) (R ⧸ I)) 0 1) hB
  obtain ⟨s₀, hs₀⟩ := Ideal.mem_span_singleton.mp hB0
  obtain ⟨s₁, hs₁⟩ := Ideal.mem_span_singleton.mp hB1
  refine ⟨![s₀, s₁], Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr
    ⟨![(B : Matrix (Fin 2) (Fin 2) R) 1 1, -(B : Matrix (Fin 2) (Fin 2) R) 1 0], ?_⟩⟩
  have hdetB := B.prop
  rw [Matrix.det_fin_two] at hdetB
  rw [dotProduct, Fin.sum_univ_two]
  have h0 : (![a, b, c] : Fin 3 → R) (0 : Fin 2).castSucc = a := rfl
  have h1 : (![a, b, c] : Fin 3 → R) (1 : Fin 2).castSucc = b := rfl
  have h2 : (![a, b, c] : Fin 3 → R) (Fin.last 2) = c := rfl
  rw [h0, h1, h2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination hdetB - (B : Matrix (Fin 2) (Fin 2) R) 1 1 * hs₀ +
    (B : Matrix (Fin 2) (Fin 2) R) 1 0 * hs₁

/-- First-row equality variant of `isStableUnimodularRow_three_iff_forall_lift`. -/
theorem isStableUnimodularRow_three_iff_forall_lift_row {R : Type*} [CommRing R] {a b c : R}
    (h : Module.IsUnimodular R ![a, b, c]) :
    Module.IsStableUnimodularRow R ![a, b, c] ↔
      ∀ A : Matrix.SpecialLinearGroup (Fin 2) (R ⧸ Ideal.span {c}),
        (A : Matrix (Fin 2) (Fin 2) (R ⧸ Ideal.span {c})) 0 =
          ![Ideal.Quotient.mk (Ideal.span {c}) a, Ideal.Quotient.mk (Ideal.span {c}) b] →
        ∃ B : Matrix.SpecialLinearGroup (Fin 2) R,
          Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {c})) B = A := by
  rw [isStableUnimodularRow_three_iff_forall_lift h]
  refine forall_congr' fun A ↦ ⟨fun hA hrow ↦ hA (congrFun hrow 0) (congrFun hrow 1),
    fun hA h0 h1 ↦ hA ?_⟩
  ext j; fin_cases j <;> assumption

private def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))

private lemma finOneSumEquiv_inl_zero (m : ℕ) : finOneSumEquiv m (Sum.inl 0) = 0 := by
  ext; simp [finOneSumEquiv]

private lemma finOneSumEquiv_inr (m : ℕ) (i : Fin m) : finOneSumEquiv m (Sum.inr i) = i.succ := by
  ext; simp [finOneSumEquiv]

private lemma lower_block_sl_of_row_zero {S : Type*} [CommRing S] {m : ℕ}
    (M : GL (Fin 1 ⊕ Fin m) S) (hdet : (M : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S).det = 1)
    (h00 : (M : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S) (Sum.inl 0) (Sum.inl 0) = 1)
    (hrow : ∀ j : Fin m,
      (M : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S) (Sum.inl 0) (Sum.inr j) = 0) :
    ∃ Y : Matrix.SpecialLinearGroup (Fin m) S,
      Matrix.lowerBlockGL (-Matrix.toBlocks₂₁ (M : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S)) * M =
        TauCeti.fromBlocksGL (1, Y.toGL) := by
  let Mmat : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S := M
  have h11 : Matrix.toBlocks₁₁ Mmat = 1 := by
    ext i j; fin_cases i; fin_cases j; simpa [Mmat, Matrix.toBlocks₁₁] using h00
  have h12 : Matrix.toBlocks₁₂ Mmat = 0 := by
    ext i j; fin_cases i; simpa [Mmat, Matrix.toBlocks₁₂] using hrow j
  have hM : Mmat = Matrix.fromBlocks 1 0 (Matrix.toBlocks₂₁ Mmat) (Matrix.toBlocks₂₂ Mmat) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Mmat, h11, h12]
  have hdetY : (Matrix.toBlocks₂₂ Mmat).det = 1 := by
    have hd := hdet
    rw [show (M : Matrix _ _ S) = Mmat from rfl, hM, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul] at hd
    exact hd
  refine ⟨⟨Matrix.toBlocks₂₂ Mmat, hdetY⟩, Units.ext ?_⟩
  rw [Units.val_mul, Matrix.coe_lowerBlockGL, TauCeti.coe_fromBlocksGL]
  change Matrix.fromBlocks 1 0 (-Matrix.toBlocks₂₁ Mmat) 1 * Mmat =
    Matrix.fromBlocks 1 0 0 (Matrix.toBlocks₂₂ Mmat)
  rw [hM, Matrix.fromBlocks_multiply]
  simp

private lemma map_surjective_sl_two_of_hasStableRange_two {R S : Type*} [CommRing R] [CommRing S]
    [Ring.HasStableRange 2 R] {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective
      (map f : Matrix.SpecialLinearGroup (Fin 2) R →* Matrix.SpecialLinearGroup (Fin 2) S) := by
  intro A
  obtain ⟨a, ha⟩ := hf ((A : Matrix (Fin 2) (Fin 2) S) 0 0)
  obtain ⟨b, hb⟩ := hf ((A : Matrix (Fin 2) (Fin 2) S) 0 1)
  obtain ⟨x, hx⟩ := hf ((A : Matrix (Fin 2) (Fin 2) S) 1 1)
  obtain ⟨y, hy⟩ := hf (-(A : Matrix (Fin 2) (Fin 2) S) 1 0)
  let c : R := 1 - (a * x + b * y)
  have hfc : f c = 0 := by
    have hdetA := A.prop
    rw [Matrix.det_fin_two] at hdetA
    calc f c = 1 - (f a * f x + f b * f y) := by simp [c]
      _ = 1 - ((A : Matrix (Fin 2) (Fin 2) S) 0 0 * (A : Matrix (Fin 2) (Fin 2) S) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) S) 0 1 * (A : Matrix (Fin 2) (Fin 2) S) 1 0) := by
          rw [ha, hb, hx, hy]; ring
      _ = 0 := by rw [hdetA, sub_self]
  have hunimod : Module.IsUnimodular R ![a, b, c] := by
    refine Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨![x, y, 1], ?_⟩
    rw [dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, c]
    ring
  exact lift_sl2_of_isStableUnimodularRow hf hfc
    ((Ring.hasStableRange_iff_forall_isStableUnimodularRow.mp ‹Ring.HasStableRange 2 R›) ![a, b, c]
      hunimod)
    A ha.symm hb.symm

/-- **Surjective $\mathrm{SL}_n$-lifting under Bass stable range at most $2$**: over commutative
rings, if `Ring.HasStableRange 2 R` holds and $f : R \twoheadrightarrow S$ is surjective, then
$\mathrm{SL}_n(R) \to \mathrm{SL}_n(S)$ is surjective for every $n \ge 2$. -/
theorem map_surjective_of_hasStableRange_two {R S : Type*} [CommRing R] [CommRing S]
    [Ring.HasStableRange 2 R] {f : R →+* S} (hf : Function.Surjective f) {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective
      (map f : Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin n) S) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction k with
  | zero => exact map_surjective_sl_two_of_hasStableRange_two hf
  | succ k ih =>
    let m : ℕ := k + 2
    change Function.Surjective
      (map f : Matrix.SpecialLinearGroup (Fin (m + 1)) R →*
        Matrix.SpecialLinearGroup (Fin (m + 1)) S)
    intro A
    have : Ring.HasStableRange 2 S := Ring.HasStableRange.of_surjective f hf
    have hrow_unimod : Module.IsUnimodular S ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) S) 0) :=
      Matrix.isUnimodular_apply_of_isUnit_det (A.prop.symm ▸ isUnit_one) 0
    have heq : Matrix.ElementaryRowEquiv S ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) S) 0)
        (Pi.single 0 1) :=
      Matrix.elementaryRowEquiv_single_of_hasStableRange (d := 2) (by decide) (by omega) hrow_unimod
    obtain ⟨eS, heS, heS_row⟩ := Matrix.elementaryRowEquiv_iff.mp heq
    have hAE_row : ∀ j : Fin (m + 1),
        (((A.toGL * eS : GL (Fin (m + 1)) S) : Matrix (Fin (m + 1)) (Fin (m + 1)) S) 0 j) =
          if j = 0 then 1 else 0 := fun j ↦ by
      simpa [Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Pi.single_apply,
        eq_comm] using congrFun heS_row j
    let σ := finOneSumEquiv m
    let MS : GL (Fin 1 ⊕ Fin m) S := σ.symm.reindexGL S (A.toGL * eS)
    have hMS_det : (MS : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S).det = 1 := by
      have hdet_eS : (eS : Matrix (Fin (m + 1)) (Fin (m + 1)) S).det = 1 :=
        congrArg Units.val (det_eq_one_of_mem_elementarySubgroup heS)
      simp [MS, Equiv.coe_reindexGL, Matrix.det_submatrix_equiv_self, Units.val_mul, A.prop,
        hdet_eS]
    have hMS00 : (MS : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S) (Sum.inl 0) (Sum.inl 0) = 1 := by
      simpa [MS, σ, Equiv.coe_reindexGL, finOneSumEquiv_inl_zero] using hAE_row 0
    have hMSrow : ∀ j : Fin m,
        (MS : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S) (Sum.inl 0) (Sum.inr j) = 0 := fun j ↦ by
      simpa [MS, σ, Equiv.coe_reindexGL, finOneSumEquiv_inl_zero, finOneSumEquiv_inr] using
        hAE_row j.succ
    obtain ⟨YS, hYS⟩ := lower_block_sl_of_row_zero MS hMS_det hMS00 hMSrow
    let LS : GL (Fin 1 ⊕ Fin m) S :=
      Matrix.lowerBlockGL (-Matrix.toBlocks₂₁ (MS : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) S))
    have hLS_mem : LS ∈ TauCeti.elementarySubgroup (Fin 1 ⊕ Fin m) S :=
      Matrix.lowerBlockGL_mem_elementarySubgroup _
    obtain ⟨YR, hYR⟩ := ih YS
    obtain ⟨eR, heR, heR_map⟩ :=
      Subgroup.mem_map.mp ((f.map_elementarySubgroup_eq_of_surjective hf).ge heS)
    obtain ⟨LR, hLR, hLR_map⟩ :=
      Subgroup.mem_map.mp ((f.map_elementarySubgroup_eq_of_surjective hf).ge hLS_mem)
    change Units.map ↑(f.mapMatrix (m := Fin (m + 1))) eR = eS at heR_map
    change Units.map ↑(f.mapMatrix (m := Fin 1 ⊕ Fin m)) LR = LS at hLR_map
    let MR : GL (Fin 1 ⊕ Fin m) R := LR⁻¹ * TauCeti.fromBlocksGL (1, YR.toGL)
    let BGL : GL (Fin (m + 1)) R := σ.reindexGL R MR * eR⁻¹
    have hBGL_det : (BGL : Matrix (Fin (m + 1)) (Fin (m + 1)) R).det = 1 := by
      have hdet_fb : Matrix.GeneralLinearGroup.det
          (TauCeti.fromBlocksGL ((1 : GL (Fin 1) R), YR.toGL)) = 1 := by
        apply Units.ext
        change (TauCeti.fromBlocksGL ((1 : GL (Fin 1) R), YR.toGL) :
          Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R).det = 1
        rw [TauCeti.coe_fromBlocksGL, Matrix.det_fromBlocks_zero₁₂, Units.val_one,
          Matrix.det_one, one_mul, coe_GL_coe_matrix, YR.prop]
      have hdet_MR : Matrix.GeneralLinearGroup.det MR = 1 := by
        dsimp only [MR]
        rw [map_mul, map_inv, det_eq_one_of_mem_elementarySubgroup hLR, hdet_fb, inv_one, one_mul]
      have hdet_re : Matrix.GeneralLinearGroup.det (σ.reindexGL R MR) = 1 := by
        apply Units.ext
        change ((σ.reindexGL R MR : GL (Fin (m + 1)) R) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) R).det = 1
        rw [Equiv.coe_reindexGL, Matrix.det_submatrix_equiv_self]
        exact congrArg Units.val hdet_MR
      have hdet_BGL : Matrix.GeneralLinearGroup.det BGL = 1 := by
        dsimp only [BGL]
        rw [map_mul, map_inv, hdet_re, det_eq_one_of_mem_elementarySubgroup heR, inv_one, one_mul]
      exact congrArg Units.val hdet_BGL
    refine ⟨⟨(BGL : Matrix (Fin (m + 1)) (Fin (m + 1)) R), hBGL_det⟩, ?_⟩
    have hmap_fb :
        Units.map ↑(f.mapMatrix (m := Fin 1 ⊕ Fin m))
            (TauCeti.fromBlocksGL ((1 : GL (Fin 1) R), YR.toGL)) =
          TauCeti.fromBlocksGL ((1 : GL (Fin 1) S), YS.toGL) := by
      apply Units.ext
      ext (i | i) (j | j)
      · simp [Matrix.one_apply, apply_ite f]
      · simp
      · simp
      · simpa using congrArg (fun X : Matrix.SpecialLinearGroup (Fin m) S ↦
          (X : Matrix (Fin m) (Fin m) S) i j) hYR
    have hmap_MR : Units.map ↑(f.mapMatrix (m := Fin 1 ⊕ Fin m)) MR = MS := by
      calc Units.map ↑(f.mapMatrix (m := Fin 1 ⊕ Fin m)) MR
          = (Units.map ↑(f.mapMatrix (m := Fin 1 ⊕ Fin m)) LR)⁻¹ *
              Units.map ↑(f.mapMatrix (m := Fin 1 ⊕ Fin m))
                (TauCeti.fromBlocksGL ((1 : GL (Fin 1) R), YR.toGL)) := by
            rw [map_mul, map_inv]
        _ = LS⁻¹ * (LS * MS) := by rw [hLR_map, hmap_fb, ← hYS]
        _ = MS := inv_mul_cancel_left LS MS
    have hmap_reindex :
        Units.map ↑(f.mapMatrix (m := Fin (m + 1))) (σ.reindexGL R MR) = A.toGL * eS := by
      have hcomm :
          Units.map ↑(f.mapMatrix (m := Fin (m + 1))) (σ.reindexGL R MR) =
            σ.reindexGL S (Units.map ↑(f.mapMatrix (m := Fin 1 ⊕ Fin m)) MR) := by
        apply Units.ext; ext i j; simp [Equiv.coe_reindexGL]
      rw [hcomm, hmap_MR]
      simp [MS]
    have hmap_BGL : Units.map ↑(f.mapMatrix (m := Fin (m + 1))) BGL = A.toGL := by
      calc Units.map ↑(f.mapMatrix (m := Fin (m + 1))) BGL
          = Units.map ↑(f.mapMatrix (m := Fin (m + 1))) (σ.reindexGL R MR) *
              (Units.map ↑(f.mapMatrix (m := Fin (m + 1))) eR)⁻¹ := by
            rw [map_mul, map_inv]
        _ = (A.toGL * eS) * eS⁻¹ := by rw [hmap_reindex, heR_map]
        _ = A.toGL := mul_inv_cancel_right A.toGL eS
    ext i j
    exact congrArg (fun g : GL (Fin (m + 1)) S ↦ (g : Matrix (Fin (m + 1)) (Fin (m + 1)) S) i j)
      hmap_BGL

end Matrix.SpecialLinearGroup

namespace Ring

/-- Over a commutative ring $R$, `Ring.HasStableRange 2 R` holds iff
$\mathrm{SL}_2(R) \to \mathrm{SL}_2(R \mathbin{/\!\!} I)$ is surjective for every ideal $I$. -/
theorem hasStableRange_two_iff_forall_surjective_sl2Map {R : Type*} [CommRing R] :
    HasStableRange 2 R ↔
      ∀ I : Ideal R,
        Function.Surjective
          (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) :
            Matrix.SpecialLinearGroup (Fin 2) R →*
              Matrix.SpecialLinearGroup (Fin 2) (R ⧸ I)) := by
  refine ⟨fun _ I ↦
    Matrix.SpecialLinearGroup.map_surjective_of_hasStableRange_two
      Ideal.Quotient.mk_surjective (le_refl 2), fun hsurj ↦ ?_⟩
  rw [hasStableRange_iff_forall_isStableUnimodularRow]
  intro r hr
  have hr_eta : r = ![r 0, r 1, r 2] := by ext i; fin_cases i <;> rfl
  rw [hr_eta] at hr ⊢
  exact (Matrix.SpecialLinearGroup.isStableUnimodularRow_three_iff_forall_lift hr).mpr
    fun A _ _ ↦ hsurj (Ideal.span {r 2}) A

/-- Over a commutative ring $R$, $\mathrm{sr}(R) \le 2$ holds iff
$\mathrm{SL}_2(R) \to \mathrm{SL}_2(R \mathbin{/\!\!} I)$ is surjective for every ideal $I$. -/
theorem bassStableRank_le_two_iff_forall_surjective_sl2Map {R : Type*} [CommRing R] :
    bassStableRank R ≤ 2 ↔
      ∀ I : Ideal R,
        Function.Surjective
          (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) :
            Matrix.SpecialLinearGroup (Fin 2) R →*
              Matrix.SpecialLinearGroup (Fin 2) (R ⧸ I)) := by
  rw [bassStableRank_le_two_iff, hasStableRange_two_iff_forall_surjective_sl2Map]

/-- Over a commutative ring $R$, $\mathrm{sr}(R) \le 2$ holds iff
$\mathrm{SL}_n(R) \to \mathrm{SL}_n(R \mathbin{/\!\!} I)$ is surjective for all $n \ge 2$ and
ideals $I$. -/
theorem bassStableRank_le_two_iff_forall_surjective_slnMap {R : Type*} [CommRing R] :
    bassStableRank R ≤ 2 ↔
      ∀ n : ℕ, 2 ≤ n → ∀ I : Ideal R,
        Function.Surjective
          (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) :
            Matrix.SpecialLinearGroup (Fin n) R →*
              Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) := by
  refine ⟨fun h n hn I ↦ ?_, fun h ↦ bassStableRank_le_two_iff_forall_surjective_sl2Map.mpr
    (h 2 (le_refl 2))⟩
  have : HasStableRange 2 R := bassStableRank_le_two_iff.mp h
  exact Matrix.SpecialLinearGroup.map_surjective_of_hasStableRange_two
    Ideal.Quotient.mk_surjective hn

/-- **Three-way $\mathrm{SL}_n$-lifting equivalence for $\mathrm{sr}(R) \le 2$**. -/
theorem bassStableRank_le_two_tfae (R : Type*) [CommRing R] :
    List.TFAE
      [ bassStableRank R ≤ 2,
        ∀ I : Ideal R,
          Function.Surjective
            (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) :
              Matrix.SpecialLinearGroup (Fin 2) R →*
                Matrix.SpecialLinearGroup (Fin 2) (R ⧸ I)),
        ∀ n : ℕ, 2 ≤ n → ∀ I : Ideal R,
          Function.Surjective
            (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) :
              Matrix.SpecialLinearGroup (Fin n) R →*
                Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) ] := by
  tfae_have 1 ↔ 2 := bassStableRank_le_two_iff_forall_surjective_sl2Map
  tfae_have 1 ↔ 3 := bassStableRank_le_two_iff_forall_surjective_slnMap
  tfae_finish

/-! ### 4. Cohn's $\mathrm{GE}_2$-rings and McGovern's theorem -/

section GE2AndMcGovern

/-- A commutative ring $R$ is a **$\mathrm{GE}_2$-ring** (in the sense of Cohn) if every special
linear matrix $A \in \mathrm{SL}_2(R)$ belongs to `TauCeti.elementarySubgroup (Fin 2) R`. -/
class IsGE2Ring (R : Type*) [CommRing R] : Prop where
  /-- Every $2 \times 2$ special linear matrix over $R$ lies in $\mathrm{E}_2(R)$. -/
  mem_elementarySubgroup :
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) R,
      A.toGL ∈ TauCeti.elementarySubgroup (Fin 2) R

/-- Characterization of `Ring.IsGE2Ring`. -/
@[simp, grind =]
theorem isGE2Ring_iff {R : Type*} [CommRing R] :
    IsGE2Ring R ↔
      ∀ A : Matrix.SpecialLinearGroup (Fin 2) R,
        A.toGL ∈ TauCeti.elementarySubgroup (Fin 2) R :=
  ⟨fun h ↦ h.mem_elementarySubgroup, fun h ↦ ⟨h⟩⟩

private lemma diagGL_inv_pair_mem_elementarySubgroup {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup.diagonal ![u, u⁻¹] ∈ TauCeti.elementarySubgroup (Fin 2) R := by
  let u₁ : GL (Fin 1) R := Matrix.GeneralLinearGroup.diagonal (fun _ : Fin 1 ↦ u)
  have hmem := TauCeti.fromBlocksGL_inv_mem_elementarySubgroup u₁
  have hre : finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (u₁, u₁⁻¹)) ∈
      TauCeti.elementarySubgroup (Fin 2) R := by
    change finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (u₁, u₁⁻¹)) ∈
      TauCeti.elementarySubgroup (Fin (1 + 1)) R
    rw [← finSumFinEquiv.map_reindexGL_elementarySubgroup (A := R)]
    exact ⟨TauCeti.fromBlocksGL (u₁, u₁⁻¹), hmem, rfl⟩
  have heq : finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (u₁, u₁⁻¹)) =
      Matrix.GeneralLinearGroup.diagonal ![u, u⁻¹] := by
    have hu₁_inv : u₁⁻¹ = Matrix.GeneralLinearGroup.diagonal (fun _ : Fin 1 ↦ u⁻¹) :=
      (map_inv Matrix.GeneralLinearGroup.diagonal (fun _ : Fin 1 ↦ u)).symm
    have hsymm0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
    have hsymm1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
    apply Units.ext
    ext i j
    rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, TauCeti.coe_fromBlocksGL, hu₁_inv]
    fin_cases i <;> fin_cases j <;>
      simp [u₁, Matrix.GeneralLinearGroup.coe_diagonal_apply_apply, hsymm0, hsymm1]
  rwa [heq] at hre

/-- **Cohn's equivalence**: `Ring.IsGE2Ring R` holds iff
`TauCeti.generalElementarySubgroup (Fin 2) R = ⊤`. -/
theorem isGE2Ring_iff_generalElementarySubgroup_eq_top {R : Type*} [CommRing R] :
    IsGE2Ring R ↔ TauCeti.generalElementarySubgroup (Fin 2) R = ⊤ := by
  rw [isGE2Ring_iff]
  constructor
  · intro hSL
    refine top_unique fun g _ ↦ ?_
    let u : Rˣ := Matrix.GeneralLinearGroup.det g
    let d : GL (Fin 2) R := Matrix.GeneralLinearGroup.diagUpdate (0 : Fin 2) u⁻¹
    have hdet_dg : (((d * g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).det = 1 := by
      have hd : (d : Matrix (Fin 2) (Fin 2) R).det = ↑u⁻¹ := by
        dsimp only [d]
        rw [Matrix.GeneralLinearGroup.diagUpdate_eq_diagGL,
          Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.det_diagonal, Fin.prod_univ_two]
        simp
      rw [Units.val_mul, Matrix.det_mul, hd]
      exact u.inv_mul
    let A : Matrix.SpecialLinearGroup (Fin 2) R :=
      ⟨((d * g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R), hdet_dg⟩
    have hA : A.toGL = d * g := Units.ext rfl
    have hmem : d * g ∈ TauCeti.generalElementarySubgroup (Fin 2) R :=
      TauCeti.elementarySubgroup_le_generalElementarySubgroup (hA ▸ hSL A)
    have hg : g = d⁻¹ * (d * g) := by group
    rw [hg]
    exact mul_mem (inv_mem (TauCeti.diagUpdate_mem_generalElementarySubgroup 0 u⁻¹)) hmem
  · intro htop A
    have hmem : A.toGL ∈ TauCeti.generalElementarySubgroup (Fin 2) R := htop ▸ Subgroup.mem_top _
    obtain ⟨d, e, he, hAe⟩ :=
      TauCeti.mem_generalElementarySubgroup_iff_exists_diagGL_mul_elementary.mp hmem
    have hd_prod : d 0 * d 1 = 1 := by
      have hdet := congrArg Matrix.GeneralLinearGroup.det hAe
      rw [Matrix.SpecialLinearGroup.coeToGL_det, map_mul, det_eq_one_of_mem_elementarySubgroup he,
        mul_one, TauCeti.det_diagGL, Fin.prod_univ_two] at hdet
      exact hdet.symm
    have hd_eq : d = ![d 0, (d 0)⁻¹] := by
      funext i
      fin_cases i
      · rfl
      · exact eq_inv_of_mul_eq_one_right hd_prod
    rw [hAe, hd_eq]
    exact mul_mem (diagGL_inv_pair_mem_elementarySubgroup (d 0)) he

private lemma toGL_mem_elementarySubgroup_of_elementaryRowEquiv {R : Type*} [CommRing R]
    {A : Matrix.SpecialLinearGroup (Fin 2) R}
    (heq : Matrix.ElementaryRowEquiv R ((A : Matrix (Fin 2) (Fin 2) R) 0) (Pi.single 0 1)) :
    A.toGL ∈ TauCeti.elementarySubgroup (Fin 2) R := by
  obtain ⟨e, he, herow⟩ := Matrix.elementaryRowEquiv_iff.mp heq
  let M : GL (Fin 2) R := A.toGL * e
  have hM00 : (M : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
    simpa [M, Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun herow 0
  have hM01 : (M : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
    simpa [M, Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun herow 1
  have hM_det : (M : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    have hdet_e : (e : Matrix (Fin 2) (Fin 2) R).det = 1 :=
      congrArg Units.val (det_eq_one_of_mem_elementarySubgroup he)
    simp [M, Units.val_mul, A.prop, hdet_e]
  have hM11 : (M : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
    rw [Matrix.det_fin_two, hM00, hM01, one_mul, zero_mul, sub_zero] at hM_det
    exact hM_det
  have hM_eq : M = TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0)
      ((M : Matrix (Fin 2) (Fin 2) R) 1 0) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hM00, hM01, hM11]
  have hM_mem : M ∈ TauCeti.elementarySubgroup (Fin 2) R :=
    hM_eq ▸ TauCeti.transvectionUnit_mem_elementarySubgroup _ _
  have hA : A.toGL = M * e⁻¹ := by simp [M]
  rw [hA]
  exact mul_mem hM_mem (inv_mem he)

/-- Every commutative ring with `Ring.HasStableRange 1` is a $\mathrm{GE}_2$-ring. -/
instance IsGE2Ring.of_hasStableRange_one {R : Type*} [CommRing R] [HasStableRange 1 R] :
    IsGE2Ring R where
  mem_elementarySubgroup A :=
    toGL_mem_elementarySubgroup_of_elementaryRowEquiv
      (Matrix.elementaryRowEquiv_single_of_hasStableRange (d := 1) (by decide) (by decide)
        (Matrix.isUnimodular_apply_of_isUnit_det (A.prop.symm ▸ isUnit_one) 0))

/-- Every Euclidean domain is a $\mathrm{GE}_2$-ring. -/
instance IsGE2Ring.of_euclideanDomain {D : Type*} [EuclideanDomain D] : IsGE2Ring D where
  mem_elementarySubgroup A := by
    suffices H : ∀ b a : D,
        (Matrix.IsRightUnimodularRow D ![a, b] →
          Matrix.ElementaryRowEquiv D ![a, b] (Pi.single 0 1)) ∧
        (Matrix.IsRightUnimodularRow D ![b, a] →
          Matrix.ElementaryRowEquiv D ![b, a] (Pi.single 0 1)) by
      have hrow : (A : Matrix (Fin 2) (Fin 2) D) 0 =
          ![(A : Matrix (Fin 2) (Fin 2) D) 0 0, (A : Matrix (Fin 2) (Fin 2) D) 0 1] := by
        ext j; fin_cases j <;> rfl
      have hunimod : Matrix.IsRightUnimodularRow D
          ![(A : Matrix (Fin 2) (Fin 2) D) 0 0, (A : Matrix (Fin 2) (Fin 2) D) 0 1] := by
        rw [← hrow, Matrix.isRightUnimodularRow_iff_isUnimodular]
        exact Matrix.isUnimodular_apply_of_isUnit_det (A.prop.symm ▸ isUnit_one) 0
      exact toGL_mem_elementarySubgroup_of_elementaryRowEquiv
        (hrow.symm ▸ (H _ _).1 hunimod)
    intro b
    refine WellFounded.induction
      (C := fun b ↦ ∀ a : D,
        (Matrix.IsRightUnimodularRow D ![a, b] →
          Matrix.ElementaryRowEquiv D ![a, b] (Pi.single 0 1)) ∧
        (Matrix.IsRightUnimodularRow D ![b, a] →
          Matrix.ElementaryRowEquiv D ![b, a] (Pi.single 0 1)))
      EuclideanDomain.r_wellFounded b fun b ih a ↦ ?_
    by_cases hb : b = 0
    · subst hb
      exact ⟨fun hu ↦ Matrix.elementaryRowEquiv_single_of_eq_zero 0 (k₀ := 1) hu rfl,
        fun hu ↦ Matrix.elementaryRowEquiv_single_of_eq_zero 0 (k₀ := 0) hu rfl⟩
    · let q : D := a / b
      let r : D := a % b
      have hlt : EuclideanDomain.r r b := EuclideanDomain.mod_lt a hb
      have hdiv : a + b * (-q) = r := by
        have h := EuclideanDomain.div_add_mod a b
        dsimp only [q, r] at h ⊢
        linear_combination -h
      constructor
      · intro hu
        have hstep := Matrix.elementaryRowEquiv_update_add_mul ![a, b]
          (by decide : (1 : Fin 2) ≠ 0) (-q)
        have hupd : Function.update (![a, b] : Fin 2 → D) (0 : Fin 2)
            ((![a, b] : Fin 2 → D) 0 + (![a, b] : Fin 2 → D) 1 * (-q)) = ![r, b] := by
          ext j; fin_cases j
          · simpa using hdiv
          · rfl
        rw [hupd] at hstep
        exact hstep.trans ((ih r hlt b).2 (hstep.isRightUnimodularRow_iff.mp hu))
      · intro hu
        have hstep := Matrix.elementaryRowEquiv_update_add_mul ![b, a]
          (by decide : (0 : Fin 2) ≠ 1) (-q)
        have hupd : Function.update (![b, a] : Fin 2 → D) (1 : Fin 2)
            ((![b, a] : Fin 2 → D) 1 + (![b, a] : Fin 2 → D) 0 * (-q)) = ![b, r] := by
          ext j; fin_cases j
          · rfl
          · simpa using hdiv
        rw [hupd] at hstep
        exact hstep.trans ((ih r hlt b).1 (hstep.isRightUnimodularRow_iff.mp hu))

/-- Surjective homomorphic images of $\mathrm{GE}_2$-rings with $\mathrm{sr}(R) \le 2$ are
$\mathrm{GE}_2$-rings. -/
theorem IsGE2Ring.of_surjective_of_hasStableRange_two {R S : Type*} [CommRing R] [CommRing S]
    [IsGE2Ring R] [HasStableRange 2 R] (f : R →+* S) (hf : Function.Surjective f) :
    IsGE2Ring S where
  mem_elementarySubgroup A := by
    obtain ⟨B, hB⟩ :=
      Matrix.SpecialLinearGroup.map_surjective_of_hasStableRange_two hf (le_refl 2) A
    have hmap : Units.map ↑(f.mapMatrix (m := Fin 2)) B.toGL = A.toGL := by
      apply Units.ext; ext i j
      exact congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) S ↦
        (X : Matrix (Fin 2) (Fin 2) S) i j) hB
    rw [← hmap]
    exact TauCeti.map_elementarySubgroup_le f ⟨B.toGL, IsGE2Ring.mem_elementarySubgroup B, rfl⟩

/-- Every quotient ring $R \mathbin{/\!\!} I$ of a $\mathrm{GE}_2$-ring $R$ with
`Ring.HasStableRange 2 R` is a $\mathrm{GE}_2$-ring. -/
instance IsGE2Ring.quotient {R : Type*} [CommRing R] [IsGE2Ring R] [HasStableRange 2 R]
    (I : Ideal R) : IsGE2Ring (R ⧸ I) :=
  IsGE2Ring.of_surjective_of_hasStableRange_two (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Concrete `[Nontrivial]` witness: $\mathbb{Q}$ is a $\mathrm{GE}_2$-ring. -/
theorem isGE2Ring_rat : IsGE2Ring ℚ := inferInstance

/-- Concrete `[Nontrivial]` witness with $\mathrm{sr}(\mathbb{Z}) = 2$: $\mathbb{Z}$ is a
$\mathrm{GE}_2$-ring. -/
theorem isGE2Ring_int : IsGE2Ring ℤ := inferInstance

/-- Over any commutative ring $T$, if every nonzero proper ideal $I$ of $T$ satisfies
`Ring.HasStableRange 1 (T ⧸ I)`, then `Ring.HasStableRange 2 T` holds. -/
theorem hasStableRange_two_of_forall_quotient_ne_bot_ne_top {T : Type*} [CommRing T]
    (h : ∀ I : Ideal T, I ≠ ⊥ → I ≠ ⊤ → HasStableRange 1 (T ⧸ I)) :
    HasStableRange 2 T := by
  refine hasStableRange_iff_normalized.mpr fun a x c hab ↦ ?_
  have hrel : x 0 * a 0 + x 1 * a 1 + c = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hab
  let I : Ideal T := Ideal.span {a 1}
  by_cases hbot : I = ⊥
  · have ha1 : a 1 = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (a 1))
    refine ⟨![0, 1], ![x 0, 1], ?_⟩
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ha1] at hrel ⊢
    linear_combination hrel
  · by_cases htop : I = ⊤
    · have hmem1 : (1 : T) ∈ Ideal.span {a 1} := by change (1 : T) ∈ I; rw [htop]; trivial
      obtain ⟨u₁, hu₁⟩ := Ideal.mem_span_singleton.mp hmem1
      refine ⟨![0, 0], ![0, u₁], ?_⟩
      rw [dotProduct, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -hu₁
    · have hsr1 : HasStableRangeOne (T ⧸ I) := hasStableRange_one_iff.mp (h I hbot htop)
      let π : T →+* T ⧸ I := Ideal.Quotient.mk I
      have hπa1 : π (a 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (a 1))
      have hbar : π (x 0) * π (a 0) + π c = 1 := by
        simpa [map_add, map_mul, hπa1] using congrArg π hrel
      obtain ⟨ybar, hybar⟩ := hsr1.exists_isUnit_add_mul hbar
      obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective ybar
      obtain ⟨u, hu⟩ := hybar
      obtain ⟨u₀, hu₀⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : T ⧸ I)
      have hmem : 1 - u₀ * (a 0 + y₀ * c) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hu₀, map_add, map_mul,
          ← hu, Units.inv_mul, sub_self]
      obtain ⟨u₁, hu₁⟩ := Ideal.mem_span_singleton.mp hmem
      refine ⟨![y₀, 0], ![u₀, u₁], ?_⟩
      rw [dotProduct, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -hu₁

/-- **McGovern's theorem**: if every nonzero proper ideal $I$ of $R \mathbin{/\!\!} \mathcal{J}(R)$
satisfies $\mathrm{sr}((R \mathbin{/\!\!} \mathcal{J}(R)) \mathbin{/\!\!} I) \le 1$, then
$\mathrm{sr}(R) \le 2$. -/
theorem bassStableRank_le_two_of_proper_quotient_jacobson {R : Type*} [CommRing R]
    (h : ∀ I : Ideal (R ⧸ Ring.jacobson R),
      I ≠ ⊥ → I ≠ ⊤ → bassStableRank ((R ⧸ Ring.jacobson R) ⧸ I) ≤ 1) :
    bassStableRank R ≤ 2 := by
  rw [← bassStableRank_quotient_jacobson R, bassStableRank_le_two_iff]
  exact hasStableRange_two_of_forall_quotient_ne_bot_ne_top fun I hbot htop ↦
    bassStableRank_le_one_iff.mp (h I hbot htop)

/-- Equality-form corollary of McGovern's theorem: if every nonzero proper ideal $I$ of
$R \mathbin{/\!\!} \mathcal{J}(R)$ satisfies
$\mathrm{sr}((R \mathbin{/\!\!} \mathcal{J}(R)) \mathbin{/\!\!} I) = 1$, then
$\mathrm{sr}(R) \le 2$. -/
theorem bassStableRank_le_two_of_proper_quotient_jacobson_eq_one {R : Type*} [CommRing R]
    (h : ∀ I : Ideal (R ⧸ Ring.jacobson R),
      I ≠ ⊥ → I ≠ ⊤ → bassStableRank ((R ⧸ Ring.jacobson R) ⧸ I) = 1) :
    bassStableRank R ≤ 2 :=
  bassStableRank_le_two_of_proper_quotient_jacobson fun I hbot htop ↦ (h I hbot htop).le

end GE2AndMcGovern

/-! ### 5. Bass's Krull Dimension Stable Range Theorem -/

section BassKrullDimension

private lemma exists_mem_le_of_finset_inf_le_prime {R : Type*} [CommRing R]
    {s : Finset (Ideal R)} {p : Ideal R} (hp : p.IsPrime) (h : s.inf id ≤ p) :
    ∃ q ∈ s, q ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, top_le_iff] at h
    exact absurd h hp.ne_top
  | @insert q s hqs ih =>
    rw [Finset.inf_insert, id_eq] at h
    rcases hp.inf_le.mp h with hqp | hsp
    · exact ⟨q, Finset.mem_insert_self q s, hqp⟩
    · obtain ⟨q', hq's, hq'p⟩ := ih hsp
      exact ⟨q', Finset.mem_insert_of_mem hq's, hq'p⟩

/-- **Minimal-prime avoidance dimension drop**: over a commutative ring $R$ with
$\mathrm{ringKrullDim}\,R \le d + 1$, if $z \in R$ avoids every minimal prime ideal of $R$, then
$\mathrm{ringKrullDim}\,(R \mathbin{/\!\!} \mathrm{Ideal.span}\,\{z\}) \le d$. -/
theorem ringKrullDim_quotient_span_singleton_le_of_notMem_minimalPrimes {R : Type*} [CommRing R]
    {d : ℕ} (hdim : ringKrullDim R ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) {z : R}
    (hz : ∀ p ∈ minimalPrimes R, z ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {z}) ≤ (d : WithBot ℕ∞) := by
  let Iz : Ideal R := Ideal.span {z}
  let π : R →+* R ⧸ Iz := Ideal.Quotient.mk Iz
  have hstrict : StrictMono (PrimeSpectrum.comap π) :=
    Monotone.strictMono_of_injective (fun _ _ hab ↦ Ideal.comap_mono hab) fun _ _ heq ↦
      PrimeSpectrum.ext_iff.mpr <|
        Ideal.comap_injective_of_surjective π Ideal.Quotient.mk_surjective
          (congrArg PrimeSpectrum.asIdeal heq)
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  let Q₀ : PrimeSpectrum R := PrimeSpectrum.comap π l.head
  have hzQ₀ : z ∈ Q₀.asIdeal := by
    change π z ∈ l.head.asIdeal
    have hπz : π z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self z)
    rw [hπz]
    exact l.head.asIdeal.zero_mem
  obtain ⟨p, hp, hpQ₀⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Q₀.asIdeal)
    bot_le
  let p₀ : PrimeSpectrum R := ⟨p, hp.isPrime⟩
  have hp_lt : p₀ < (l.map (PrimeSpectrum.comap π) hstrict).head := by
    change p₀ < Q₀
    exact lt_of_le_of_ne hpQ₀ fun heq ↦ hz p hp (by
      have hP : p = Q₀.asIdeal := congrArg PrimeSpectrum.asIdeal heq
      exact hP.symm ▸ hzQ₀)
  let l' : LTSeries (PrimeSpectrum R) := (l.map (PrimeSpectrum.comap π) hstrict).cons p₀ hp_lt
  have hl'_eq : l'.length = l.length + 1 := by
    dsimp only [l']
    rw [RelSeries.cons_length]
    rfl
  have hlen : ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hl'_eq]
    exact (Order.LTSeries.length_le_krullDim l').trans hdim
  have hnat : l.length + 1 ≤ d + 1 := by exact_mod_cast hlen
  have hle_d : l.length ≤ d := by omega
  exact_mod_cast hle_d

private lemma exists_mem_sup_span_notMem_minimalPrimes {R : Type*} [CommRing R]
    [IsNoetherianRing R] {m : ℕ} {aInit xInit : Fin m → R} {aLast xLast b : R}
    (hrel : (∑ i : Fin m, xInit i * aInit i) + xLast * aLast + b = 1) :
    ∃ y ∈ Ideal.span {b} ⊔ Ideal.span (Set.range aInit),
      ∀ p ∈ minimalPrimes R, aLast + y ∉ p := by
  classical
  let P : Finset (Ideal R) := (minimalPrimes.finite_of_isNoetherianRing R).toFinset
  have hmemP : ∀ p : Ideal R, p ∈ P ↔ p ∈ minimalPrimes R := fun p ↦ Set.Finite.mem_toFinset _
  let Pin : Finset (Ideal R) := P.filter fun p ↦ aLast ∈ p
  let Pout : Finset (Ideal R) := P.filter fun p ↦ aLast ∉ p
  let J : Ideal R := Ideal.span {b} ⊔ Ideal.span (Set.range aInit)
  let K : Ideal R := J ⊓ Pout.inf id
  have hJ_not_le : ∀ p ∈ Pin, ¬ J ≤ p := by
    intro p hp hJp
    obtain ⟨hpP, haLast⟩ := Finset.mem_filter.mp hp
    have hp_prime : p.IsPrime := ((hmemP p).mp hpP).isPrime
    have hb_mem : b ∈ p := hJp (Submodule.mem_sup_left (Ideal.mem_span_singleton_self b))
    have ha_mem : ∀ i : Fin m, aInit i ∈ p := fun i ↦
      hJp (Submodule.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    have hsum_mem : ∑ i : Fin m, xInit i * aInit i ∈ p :=
      p.sum_mem fun i _ ↦ p.mul_mem_left (xInit i) (ha_mem i)
    have h1_mem : (1 : R) ∈ p :=
      hrel ▸ p.add_mem (p.add_mem hsum_mem (p.mul_mem_left xLast haLast)) hb_mem
    exact hp_prime.ne_top ((Ideal.eq_top_iff_one p).mpr h1_mem)
  have hK_not_le : ∀ p ∈ Pin, ¬ K ≤ p := by
    intro p hp hKp
    obtain ⟨hpP, haLast⟩ := Finset.mem_filter.mp hp
    have hp_min : p ∈ minimalPrimes R := (hmemP p).mp hpP
    rcases hp_min.isPrime.inf_le.mp hKp with hJp | hinfp
    · exact hJ_not_le p hp hJp
    · obtain ⟨q, hqOut, hqp⟩ := exists_mem_le_of_finset_inf_le_prime hp_min.isPrime hinfp
      obtain ⟨hqP, haNot⟩ := Finset.mem_filter.mp hqOut
      have hq_min : q ∈ minimalPrimes R := (hmemP q).mp hqP
      have hpq : p ≤ q := hp_min.2 ⟨hq_min.isPrime, bot_le⟩ hqp
      exact haNot (le_antisymm hqp hpq ▸ haLast)
  have hnot_sub : ¬ ((K : Set R) ⊆ ⋃ p ∈ (↑Pin : Set (Ideal R)), (p : Set R)) := by
    rw [Ideal.subset_union_prime (⊥ : Ideal R) (⊥ : Ideal R) fun p hp _ _ ↦
      ((hmemP p).mp (Finset.mem_filter.mp hp).1).isPrime]
    rintro ⟨p, hp, hKp⟩
    exact hK_not_le p hp hKp
  obtain ⟨y, hyK, hyNot⟩ := Set.not_subset.mp hnot_sub
  have hyPin : ∀ p ∈ Pin, y ∉ p := fun p hp hyp ↦
    hyNot (Set.mem_biUnion (Finset.mem_coe.mpr hp) hyp)
  refine ⟨y, (inf_le_left : K ≤ J) hyK, fun p hp hzp ↦ ?_⟩
  have hpP : p ∈ P := (hmemP p).mpr hp
  by_cases ha : aLast ∈ p
  · have hy_mem : y ∈ p := by
      have heq : y = (aLast + y) - aLast := by abel
      exact heq ▸ p.sub_mem hzp ha
    exact hyPin p (Finset.mem_filter.mpr ⟨hpP, ha⟩) hy_mem
  · have hpOut : p ∈ Pout := Finset.mem_filter.mpr ⟨hpP, ha⟩
    have hKp : K ≤ p := inf_le_right.trans (Finset.inf_le hpOut)
    have hy_mem : y ∈ p := hKp hyK
    have ha_mem : aLast ∈ p := by
      have heq : aLast = (aLast + y) - y := by abel
      exact heq ▸ p.sub_mem hzp hy_mem
    exact ha ha_mem

/-- **Bass's Krull Dimension Stable Range Theorem**: for every commutative Noetherian ring $R$ and
every $d \in \mathbb{N}$ with $\mathrm{ringKrullDim}\,R \le d$, $R$ has Bass stable range at most
$d + 1$ (`Ring.HasStableRange (d + 1) R`). -/
theorem hasStableRange_succ_of_ringKrullDim_le (R : Type u) [CommRing R] [IsNoetherianRing R]
    (d : ℕ) (hdim : ringKrullDim R ≤ (d : WithBot ℕ∞)) :
    HasStableRange (d + 1) R := by
  induction d generalizing R with
  | zero =>
    have : KrullDimLE 0 R := krullDimLE_iff.mpr (by simpa using hdim)
    have : IsArtinianRing R := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    exact HasStableRange.of_hasStableRangeOne
  | succ d ih =>
    refine hasStableRange_iff_normalized.mpr fun a x b hab ↦ ?_
    let aInit : Fin (d + 1) → R := fun i ↦ a i.castSucc
    let xInit : Fin (d + 1) → R := fun i ↦ x i.castSucc
    let aLast : R := a (Fin.last (d + 1))
    let xLast : R := x (Fin.last (d + 1))
    have hrel : (∑ i : Fin (d + 1), xInit i * aInit i) + xLast * aLast + b = 1 := by
      simpa [dotProduct, Fin.sum_univ_castSucc, aInit, xInit, aLast, xLast] using hab
    obtain ⟨y, hyJ, hz_min⟩ := exists_mem_sup_span_notMem_minimalPrimes hrel
    let z : R := aLast + y
    have hdim_quot : ringKrullDim (R ⧸ Ideal.span {z}) ≤ (d : WithBot ℕ∞) :=
      ringKrullDim_quotient_span_singleton_le_of_notMem_minimalPrimes (by simpa using hdim) hz_min
    have hsr_quot : HasStableRange (d + 1) (R ⧸ Ideal.span {z}) :=
      ih (R ⧸ Ideal.span {z}) hdim_quot
    rcases Submodule.mem_sup.mp hyJ with ⟨yb, hyb, ya, hya, hy_eq⟩
    obtain ⟨sLast, hsLast⟩ := Ideal.mem_span_singleton.mp hyb
    obtain ⟨t, ht⟩ := Ideal.mem_span_range_iff_exists_fun.mp hya
    have hy_decomp : y = sLast * b + ∑ i : Fin (d + 1), t i * aInit i := by
      calc y = yb + ya := hy_eq.symm
        _ = sLast * b + ∑ i : Fin (d + 1), t i * aInit i := by rw [hsLast, ← ht, mul_comm b]
    let π : R →+* R ⧸ Ideal.span {z} := Ideal.Quotient.mk (Ideal.span {z})
    have hπz : π z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self z)
    have hquot_rel :
        (fun i : Fin (d + 1) ↦ π (xInit i - xLast * t i)) ⬝ᵥ (fun i : Fin (d + 1) ↦ π (aInit i)) +
          π (1 - xLast * sLast) * π b = 1 := by
      have hlift_rel :
          (∑ i : Fin (d + 1), (xInit i - xLast * t i) * aInit i) +
            (1 - xLast * sLast) * b + xLast * z = 1 := by
        have hz_def : z = aLast + (sLast * b + ∑ i : Fin (d + 1), t i * aInit i) := by
          rw [← hy_decomp]
        rw [hz_def]
        calc (∑ i : Fin (d + 1), (xInit i - xLast * t i) * aInit i) +
              (1 - xLast * sLast) * b +
              xLast * (aLast + (sLast * b + ∑ i : Fin (d + 1), t i * aInit i))
            = (∑ i : Fin (d + 1), (xInit i - xLast * t i) * aInit i +
                ∑ i : Fin (d + 1), xLast * (t i * aInit i)) + xLast * aLast + b := by
              rw [mul_add, mul_add, Finset.mul_sum]; ring
          _ = (∑ i : Fin (d + 1), xInit i * aInit i) + xLast * aLast + b := by
              rw [← Finset.sum_add_distrib]
              exact congrArg₂ (· + ·)
                (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring) rfl) rfl
          _ = 1 := hrel
      simpa [dotProduct, map_sum, hπz] using congrArg π hlift_rel
    obtain ⟨sBar, uBar, huBar⟩ :=
      hsr_quot.exists_unimodular_add_mul (fun i ↦ π (aInit i))
        (fun i ↦ π (xInit i - xLast * t i)) (π b) (π (1 - xLast * sLast)) hquot_rel
    choose s hs using fun i ↦ Ideal.Quotient.mk_surjective (sBar i)
    choose u hu using fun i ↦ Ideal.Quotient.mk_surjective (uBar i)
    have hmem_z : 1 - ∑ i : Fin (d + 1), u i * (aInit i + s i * b) ∈ Ideal.span {z} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sum]
      have hsum_eq :
          (∑ i : Fin (d + 1), π (u i * (aInit i + s i * b))) =
            uBar ⬝ᵥ fun i ↦ π (aInit i) + sBar i * π b := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_add, map_mul]
        dsimp only [π]
        rw [hs i, hu i]
      rw [hsum_eq, huBar, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem_z
    let yVec : Fin (d + 2) → R :=
      Fin.snoc (α := fun _ ↦ R) s (sLast - ∑ i : Fin (d + 1), t i * s i)
    let uVec : Fin (d + 2) → R := Fin.snoc (α := fun _ ↦ R) (fun i ↦ u i + w * t i) w
    refine ⟨yVec, uVec, ?_⟩
    have hz_id :
        z = (∑ i : Fin (d + 1), t i * (aInit i + s i * b)) +
          (aLast + (sLast - ∑ i : Fin (d + 1), t i * s i) * b) := by
      calc z = aLast + (sLast * b + ∑ i : Fin (d + 1), t i * aInit i) := by rw [← hy_decomp]
        _ = (∑ i : Fin (d + 1), t i * aInit i + ∑ i : Fin (d + 1), t i * s i * b) +
              (aLast + (sLast - ∑ i : Fin (d + 1), t i * s i) * b) := by
            rw [← Finset.sum_mul]; ring
        _ = (∑ i : Fin (d + 1), t i * (aInit i + s i * b)) +
              (aLast + (sLast - ∑ i : Fin (d + 1), t i * s i) * b) := by
            rw [← Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [yVec, uVec, Fin.snoc_castSucc, Fin.snoc_last]
    change (∑ i : Fin (d + 1), (u i + w * t i) * (aInit i + s i * b)) +
        w * (aLast + (sLast - ∑ i : Fin (d + 1), t i * s i) * b) = 1
    calc (∑ i : Fin (d + 1), (u i + w * t i) * (aInit i + s i * b)) +
          w * (aLast + (sLast - ∑ i : Fin (d + 1), t i * s i) * b)
        = (∑ i : Fin (d + 1), u i * (aInit i + s i * b)) +
            w * ((∑ i : Fin (d + 1), t i * (aInit i + s i * b)) +
              (aLast + (sLast - ∑ i : Fin (d + 1), t i * s i) * b)) := by
            rw [mul_add w (∑ i : Fin (d + 1), t i * (aInit i + s i * b)), Finset.mul_sum,
              ← add_assoc, ← Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin (d + 1), u i * (aInit i + s i * b)) + z * w := by
            rw [← hz_id, mul_comm w z]
      _ = 1 := by linear_combination -hw

/-- **Bass's Krull dimension bound on `Ring.bassStableRank`**: for every commutative Noetherian ring
$R$ with $\mathrm{ringKrullDim}\,R \le d$, $\mathrm{sr}(R) \le d + 1$. -/
theorem bassStableRank_le_of_ringKrullDim_le (R : Type*) [CommRing R] [IsNoetherianRing R] (d : ℕ)
    (hdim : ringKrullDim R ≤ (d : WithBot ℕ∞)) :
    bassStableRank R ≤ (d + 1 : ℕ∞) := by
  have : HasStableRange (d + 1) R := hasStableRange_succ_of_ringKrullDim_le R d hdim
  exact_mod_cast bassStableRank_le_natCast_iff.mpr inferInstance

end BassKrullDimension

end Ring

namespace Polynomial

/-- The integral polynomial ring $\mathbb{Z}[X]$ has Krull dimension $2$. -/
theorem ringKrullDim_int : ringKrullDim (Polynomial ℤ) = 2 := by
  have hnot_field : ¬ IsField ℤ := fun h ↦ by
    obtain ⟨u, hu⟩ := h.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0)
    omega
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ hnot_field]
  rfl

/-- By Bass's Krull Dimension Stable Range Theorem, $\mathbb{Z}[X]$ has Bass stable range at most
$3$. -/
instance hasStableRange_three_int : Ring.HasStableRange 3 (Polynomial ℤ) :=
  Ring.hasStableRange_succ_of_ringKrullDim_le (Polynomial ℤ) 2
    (by rw [ringKrullDim_int]; rfl)

/-- The integral polynomial ring $\mathbb{Z}[X]$ satisfies $\mathrm{sr}(\mathbb{Z}[X]) \le 3$. -/
theorem bassStableRank_int_le_three : Ring.bassStableRank (Polynomial ℤ) ≤ 3 :=
  Ring.bassStableRank_le_three_iff.mpr inferInstance

end Polynomial
