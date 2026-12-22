module

public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Binary Reed–Muller Minimum Weight, Flat Incidence Vectors, and Subspace Parity

This module develops set and affine-subspace ("flat") indicator words `TauCeti.flatIndicator`,
the binary Plotkin $(u \mid u + v)$ recursion for $\mathcal{R}_2(r, m + 1)$, the exact minimum
distance $d(\mathcal{R}_2(r, m)) = 2^{m - r}$, the classification of minimum-weight codewords as
incidence vectors of $(m - r)$-flats, generation of $\mathcal{R}_2(r, m)$ by $(m - r)$-flat
indicators, affine-subspace intersection parity and coordinate-flat dot-product identities, and
concrete binary witnesses on $\mathcal{R}_2(1, 3)$ and $\mathcal{R}_2(2, 4)$.

## Main declarations

* `TauCeti.flatIndicator`, `TauCeti.flatIndicator_def`, `TauCeti.flatIndicator_of_mem`,
  `TauCeti.flatIndicator_of_notMem`, `TauCeti.flatIndicator_apply`, `TauCeti.flatIndicator_empty`,
  `TauCeti.flatIndicator_univ`, `TauCeti.flatIndicator_inter_apply`,
  `TauCeti.flatIndicator_inter`, `TauCeti.flatIndicator_compl`,
  `TauCeti.flatIndicator_eq_one_iff`, `TauCeti.flatIndicator_eq_zero_iff`,
  `TauCeti.flatIndicator_injective`, `TauCeti.flatIndicator_inj`,
  `TauCeti.flatIndicator_add_zmod_two`, `TauCeti.hammingNorm_flatIndicator`,
  `TauCeti.dotProduct_flatIndicator`, `TauCeti.aglFuncRep_flatIndicator`.
* `TauCeti.ncard_affineSubspace_eq_pow_finrank_direction`,
  `TauCeti.ncard_affineSubspace_eq_zero_or_two_pow`, `TauCeti.finrank_direction_le`,
  `TauCeti.flatIndicator_mem_reedMullerCode_of_finrank_le`,
  `TauCeti.flatIndicator_mem_reedMullerCode_of_finrank`.
* `TauCeti.coordAffineSubspace`, `TauCeti.coordAffineSubspace_def`,
  `TauCeti.coe_coordAffineSubspace`, `TauCeti.mem_coordAffineSubspace_iff`,
  `TauCeti.coordAffineSubspace_nonempty`, `TauCeti.finrank_direction_coordAffineSubspace`,
  `TauCeti.coordOneFlat`, `TauCeti.coordOneFlat_def`, `TauCeti.coe_coordOneFlat`,
  `TauCeti.mem_coordOneFlat_iff`, `TauCeti.finrank_direction_coordOneFlat`,
  `TauCeti.coordZeroFlat`, `TauCeti.coordZeroFlat_def`, `TauCeti.coe_coordZeroFlat`,
  `TauCeti.mem_coordZeroFlat_iff`, `TauCeti.finrank_direction_coordZeroFlat`.
* `TauCeti.rmSplit₀`, `TauCeti.rmSplit₀_def`, `TauCeti.rmSplit₀_apply`,
  `TauCeti.rmSplit₀_zero`, `TauCeti.rmSplit₀_add`, `TauCeti.rmSplit₁`,
  `TauCeti.rmSplit₁_def`, `TauCeti.rmSplit₁_apply`, `TauCeti.rmSplit₁_zero`,
  `TauCeti.rmSplit₁_add`, `TauCeti.mem_reedMullerCode_succ_iff`,
  `TauCeti.hammingNorm_eq_add_split`.
* `TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two`,
  `TauCeti.hammingMinDist_reedMullerCode_zmod_two`,
  `TauCeti.mem_reedMullerCode_and_hammingNorm_eq_iff`,
  `TauCeti.reedMullerCode_eq_span_flatIndicator`.
* `TauCeti.ncard_affineSubspace_inter_eq_zero_or_two_pow`,
  `TauCeti.even_ncard_affineSubspace_inter_of_one_le_finrank`,
  `TauCeti.dotProduct_flatIndicator_affineSubspace_eq_zero_of_one_le_finrank`,
  `TauCeti.dotProduct_flatIndicator_affineSubspace_eq_zero_of_one_le_finrank_inf_direction`,
  `TauCeti.monomialFun_indicator_eq_flatIndicator_coordOneFlat`,
  `TauCeti.ncard_coordOneFlat_inter_coordAffineSubspace`,
  `TauCeti.ncard_coordOneFlat_inter_coordZeroFlat`,
  `TauCeti.dotProduct_flatIndicator_coordOneFlat_coordAffineSubspace_eq_one_iff`,
  `TauCeti.dotProduct_flatIndicator_coordOneFlat_coordZeroFlat_eq_one_iff`,
  `TauCeti.dotProduct_monomialFun_coordZeroFlat`.
* `TauCeti.hammingMinDist_reedMullerCode_zmod_two_one_three`,
  `TauCeti.nontrivial_reedMullerCode_zmod_two_one_three`,
  `TauCeti.hammingMinDist_reedMullerCode_zmod_two_two_four`,
  `TauCeti.nontrivial_reedMullerCode_zmod_two_two_four`,
  `TauCeti.flatIndicator_coordZeroFlat_mem_reedMullerCode_one_three`,
  `TauCeti.flatIndicator_singleton_zero_notMem_reedMullerCode_one_three`.

## References

* Hoang Ly, Emina Soljanin, V. Lalitha, *On the Service Rate Region of Reed-Muller Codes*,
  arXiv:2501.13105 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset Matrix MvPolynomial Submodule
open scoped BigOperators

namespace TauCeti

/-! ### 1. Set and flat indicator words -/

section FlatIndicator

/-- Incidence vector of a set `S : Set ι` taking values in a semiring `F`: `1` on `S` and `0`
outside `S`. -/
def flatIndicator (F : Type*) [Semiring F] {ι : Type*} (S : Set ι) : ι → F :=
  Set.indicator S fun _ ↦ 1

/-- Definitional formula for `TauCeti.flatIndicator`. -/
theorem flatIndicator_def (F : Type*) [Semiring F] {ι : Type*} (S : Set ι) :
    flatIndicator F S = Set.indicator S fun _ ↦ 1 :=
  (rfl)

/-- At any `x ∈ S`, `flatIndicator F S x` equals `1`. -/
@[simp]
theorem flatIndicator_of_mem {F ι : Type*} [Semiring F] {S : Set ι} {x : ι} (hx : x ∈ S) :
    flatIndicator F S x = 1 :=
  Set.indicator_of_mem hx _

/-- At any `x ∉ S`, `flatIndicator F S x` equals `0`. -/
@[simp]
theorem flatIndicator_of_notMem {F ι : Type*} [Semiring F] {S : Set ι} {x : ι} (hx : x ∉ S) :
    flatIndicator F S x = 0 :=
  Set.indicator_of_notMem hx _

/-- Pointwise evaluation formula for `TauCeti.flatIndicator`. -/
@[simp, grind =]
theorem flatIndicator_apply (F : Type*) [Semiring F] {ι : Type*} (S : Set ι) (x : ι)
    [Decidable (x ∈ S)] :
    flatIndicator F S x = if x ∈ S then 1 else 0 :=
  Set.indicator_apply S _ x

/-- The indicator of the empty set is `0`. -/
@[simp]
theorem flatIndicator_empty (F : Type*) [Semiring F] (ι : Type*) :
    flatIndicator F (∅ : Set ι) = 0 := by
  ext x; simp

/-- The indicator of `Set.univ` is `1`. -/
@[simp]
theorem flatIndicator_univ (F : Type*) [Semiring F] (ι : Type*) :
    flatIndicator F (Set.univ : Set ι) = 1 := by
  ext x; simp

/-- Pointwise multiplication of indicator words equals the indicator of the intersection. -/
theorem flatIndicator_inter_apply (F : Type*) [Semiring F] {ι : Type*} (S T : Set ι) (x : ι) :
    flatIndicator F S x * flatIndicator F T x = flatIndicator F (S ∩ T) x := by
  classical
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]

/-- Pointwise product of `flatIndicator F S` and `flatIndicator F T` is
`flatIndicator F (S ∩ T)`. -/
@[simp]
theorem flatIndicator_inter (F : Type*) [Semiring F] {ι : Type*} (S T : Set ι) :
    flatIndicator F S * flatIndicator F T = flatIndicator F (S ∩ T) :=
  funext (flatIndicator_inter_apply F S T)

/-- Over a nontrivial semiring, `flatIndicator F S x = 1` if and only if `x ∈ S`. -/
@[simp]
theorem flatIndicator_eq_one_iff {F ι : Type*} [Semiring F] [Nontrivial F] {S : Set ι} {x : ι} :
    flatIndicator F S x = 1 ↔ x ∈ S := by
  classical
  rw [flatIndicator_apply]
  split_ifs with hx <;> simp [hx, zero_ne_one]

/-- Over a nontrivial semiring, `flatIndicator F S x = 0` if and only if `x ∉ S`. -/
@[simp]
theorem flatIndicator_eq_zero_iff {F ι : Type*} [Semiring F] [Nontrivial F] {S : Set ι} {x : ι} :
    flatIndicator F S x = 0 ↔ x ∉ S := by
  classical
  rw [flatIndicator_apply]
  split_ifs with hx <;> simp [hx, one_ne_zero]

/-- Over a nontrivial semiring, `flatIndicator F` is injective on `Set ι`. -/
theorem flatIndicator_injective (F : Type*) [Semiring F] [Nontrivial F] (ι : Type*) :
    Function.Injective (flatIndicator F : Set ι → ι → F) := by
  intro S T hST
  ext x
  have hx := congrFun hST x
  rw [← flatIndicator_eq_one_iff (F := F), ← flatIndicator_eq_one_iff (F := F), hx]

/-- Over a nontrivial semiring, `flatIndicator F S = flatIndicator F T` if and only if `S = T`. -/
@[simp]
theorem flatIndicator_inj {F ι : Type*} [Semiring F] [Nontrivial F] {S T : Set ι} :
    flatIndicator F S = flatIndicator F T ↔ S = T :=
  (flatIndicator_injective F ι).eq_iff

/-- Over a finite coordinate type `ι`, the Hamming norm of `flatIndicator F S` equals `S.ncard`. -/
theorem hammingNorm_flatIndicator {F ι : Type*} [Semiring F] [Nontrivial F] [Fintype ι]
    [DecidableEq F] (S : Set ι) :
    hammingNorm (flatIndicator F S) = S.ncard := by
  classical
  rw [hammingNorm, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- Over a ring, `1 - flatIndicator F S` is the indicator of the complement `Sᶜ`. -/
theorem flatIndicator_compl (F : Type*) [Ring F] {ι : Type*} (S : Set ι) :
    1 - flatIndicator F S = flatIndicator F Sᶜ := by
  classical
  ext x; by_cases hx : x ∈ S <;> simp [hx]

/-- Covariant `AGL(m, F)` action on a set indicator precomposes by `aglActVec σ`. -/
theorem aglFuncRep_flatIndicator {F : Type*} [Ring F] {m : ℕ} (σ : affineGeneralLinearGroup m F)
    (S : Set (Fin m → F)) :
    aglFuncRep F m σ (flatIndicator F S) = flatIndicator F (aglActVec σ ⁻¹' S) := by
  classical
  ext x; simp [aglFuncRep_apply]

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

/-- Over `ZMod 2`, addition of set indicators corresponds to symmetric difference `symmDiff`. -/
theorem flatIndicator_add_zmod_two {ι : Type*} (S T : Set ι) :
    flatIndicator (ZMod 2) S + flatIndicator (ZMod 2) T =
      flatIndicator (ZMod 2) (symmDiff S T) := by
  classical
  ext x
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;>
    simp [hxS, hxT, Set.mem_symmDiff, zmod_two_add_self]

/-- Over `ZMod 2`, the dot product of two set indicators equals `((S ∩ T).ncard : ZMod 2)`. -/
theorem dotProduct_flatIndicator {ι : Type*} [Fintype ι] (S T : Set ι) :
    flatIndicator (ZMod 2) S ⬝ᵥ flatIndicator (ZMod 2) T = ((S ∩ T).ncard : ZMod 2) := by
  classical
  have hmul : flatIndicator (ZMod 2) S ⬝ᵥ flatIndicator (ZMod 2) T =
      ∑ x : ι, flatIndicator (ZMod 2) (S ∩ T) x := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun x _ ↦ flatIndicator_inter_apply (ZMod 2) S T x
  rw [hmul, Set.ncard_eq_toFinset_card']
  have hsum : ∑ x : ι, flatIndicator (ZMod 2) (S ∩ T) x =
      ∑ x ∈ (S ∩ T).toFinset, (1 : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S ∩ T)]
    have hf : Finset.univ.filter (· ∈ S ∩ T) = (S ∩ T).toFinset := by ext x; simp
    have hleft : (∑ x ∈ Finset.univ.filter (· ∈ S ∩ T),
        flatIndicator (ZMod 2) (S ∩ T) x) = ∑ x ∈ (S ∩ T).toFinset, (1 : ZMod 2) := by
      rw [hf]; exact Finset.sum_congr rfl fun x hx ↦ by simp [(Set.mem_toFinset).mp hx]
    have hright : (∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ S ∩ T),
        flatIndicator (ZMod 2) (S ∩ T) x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [hleft, hright, add_zero]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

end FlatIndicator

/-! ### 2. Affine subspaces in $\mathbb{F}_2^m$ and Reed–Muller membership -/

section BinaryFlats

/-- Every nonempty affine subspace `L` of `Fin m → ZMod 2` has cardinality
`2 ^ Module.finrank (ZMod 2) L.direction`. -/
theorem ncard_affineSubspace_eq_pow_finrank_direction {m : ℕ}
    {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)} (hL : (L : Set (Fin m → ZMod 2)).Nonempty) :
    (L : Set (Fin m → ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) L.direction := by
  rw [← Nat.card_coe_set_eq (L : Set (Fin m → ZMod 2))]
  simpa [ZMod.card] using AffineSubspace.card_eq_pow_finrank_direction (K := ZMod 2) hL

/-- Any affine subspace `L` of `Fin m → ZMod 2` has cardinality `0` or
`2 ^ Module.finrank (ZMod 2) L.direction`. -/
theorem ncard_affineSubspace_eq_zero_or_two_pow {m : ℕ}
    (L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    (L : Set (Fin m → ZMod 2)).ncard = 0 ∨
      (L : Set (Fin m → ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) L.direction := by
  rcases L.eq_bot_or_nonempty with rfl | hL
  · simp
  · exact Or.inr (ncard_affineSubspace_eq_pow_finrank_direction hL)

/-- The direction of any affine subspace of `Fin m → ZMod 2` has dimension at most `m`. -/
theorem finrank_direction_le {m : ℕ} (L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) L.direction ≤ m := by
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le L.direction

/-- Any nonempty affine subspace `L` of `Fin m → ZMod 2` of codimension `m - finrank L.direction`
at most `r` has its indicator `flatIndicator (ZMod 2) (L : Set _)` in
`reedMullerCode (ZMod 2) r m`. -/
theorem flatIndicator_mem_reedMullerCode_of_finrank_le {m : ℕ} {r : ℤ}
    {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)} (hL : (L : Set (Fin m → ZMod 2)).Nonempty)
    (hdim : ((m - Module.finrank (ZMod 2) L.direction : ℕ) : ℤ) ≤ r) :
    flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) ∈ reedMullerCode (ZMod 2) r m := by
  rcases hL with ⟨p₀, hp₀⟩
  let d : ℕ := m - Module.finrank (ZMod 2) L.direction
  let W : Submodule (ZMod 2) (Fin m → ZMod 2) := L.direction
  have hdual_dim : Module.finrank (ZMod 2) (Submodule.euclideanDual W) = d := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual W
    rw [Fintype.card_fin] at hsum
    change Module.finrank (ZMod 2) (Submodule.euclideanDual W) =
      m - Module.finrank (ZMod 2) W
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) (Submodule.euclideanDual W) hdual_dim
  have hmem_W : ∀ v : Fin m → ZMod 2, v ∈ W ↔ ∀ i : Fin d, (b i : Fin m → ZMod 2) ⬝ᵥ v = 0 := by
    intro v
    refine ⟨fun hv i ↦ Submodule.mem_euclideanDual'.mp (b i).property v hv, fun hv ↦ ?_⟩
    rw [← Submodule.euclideanDual_euclideanDual W, Submodule.mem_euclideanDual']
    intro w hw
    have hw' : w = ∑ i : Fin d, b.repr ⟨w, hw⟩ i • (b i : Fin m → ZMod 2) := by
      have h := congrArg (Subtype.val : Submodule.euclideanDual W → Fin m → ZMod 2)
        (b.sum_repr ⟨w, hw⟩).symm
      rwa [Submodule.coe_sum] at h
    rw [hw']
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmul : ∀ j : Fin m, v j * ((b.repr ⟨w, hw⟩) i * (b i : Fin m → ZMod 2) j) =
        (b.repr ⟨w, hw⟩) i * (v j * (b i : Fin m → ZMod 2) j) := fun j ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum]
    have hvi : v ⬝ᵥ (b i : Fin m → ZMod 2) = 0 := by
      simpa [dotProduct_comm] using hv i
    rw [show (∑ j : Fin m, v j * (b i : Fin m → ZMod 2) j) = v ⬝ᵥ (b i : Fin m → ZMod 2) from rfl,
      hvi, mul_zero]
  let linForm : Fin d → MvPolynomial (Fin m) (ZMod 2) := fun i ↦
    1 + MvPolynomial.C ((b i : Fin m → ZMod 2) ⬝ᵥ p₀) +
      ∑ j : Fin m, MvPolynomial.C ((b i : Fin m → ZMod 2) j) * MvPolynomial.X j
  let P : MvPolynomial (Fin m) (ZMod 2) := ∏ i : Fin d, linForm i
  have hlin_deg : ∀ i : Fin d, (linForm i).totalDegree ≤ 1 := fun i ↦ by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X j).le
  have hP_deg : P.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ linForm).trans ?_
    calc
      ∑ i : Fin d, (linForm i).totalDegree ≤ ∑ _i : Fin d, 1 :=
        Finset.sum_le_sum fun i _ ↦ hlin_deg i
      _ = d := by simp
  have heval_lin : ∀ (i : Fin d) (x : Fin m → ZMod 2),
      MvPolynomial.eval x (linForm i) = 1 - (b i : Fin m → ZMod 2) ⬝ᵥ (x - p₀) := by
    intro i x
    simp only [linForm, map_add, map_one, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    have hdot_sub : (b i : Fin m → ZMod 2) ⬝ᵥ (x - p₀) =
        (∑ j : Fin m, (b i : Fin m → ZMod 2) j * x j) - (b i : Fin m → ZMod 2) ⬝ᵥ p₀ := by
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hdot_sub]
    rcases zmod_two_eq_zero_or_one ((b i : Fin m → ZMod 2) ⬝ᵥ p₀) with hp | hp <;>
      rcases zmod_two_eq_zero_or_one (∑ j : Fin m, (b i : Fin m → ZMod 2) j * x j) with
        hx | hx <;>
      · simp only [hp, hx]; decide
  have heval_P : evalFuncLinearMap (ZMod 2) m P =
      flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) := by
    ext x
    rw [evalFuncLinearMap_apply]
    simp only [P, MvPolynomial.eval_prod]
    classical
    rw [flatIndicator_apply]
    by_cases hx : x ∈ (L : Set (Fin m → ZMod 2))
    · rw [ite_eq_left hx]
      have hv : x - p₀ ∈ W := AffineSubspace.vsub_mem_direction hx hp₀
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [heval_lin, (hmem_W (x - p₀)).mp hv i, sub_zero]
    · rw [ite_eq_right hx]
      have hv : x - p₀ ∉ W := fun hmem ↦ hx (by
        have hadd := AffineSubspace.vadd_mem_of_mem_direction hmem hp₀
        simpa using hadd)
      have hex : ∃ i : Fin d, (b i : Fin m → ZMod 2) ⬝ᵥ (x - p₀) ≠ 0 := by
        by_contra hall; push Not at hall; exact hv ((hmem_W (x - p₀)).mpr hall)
      rcases hex with ⟨i₀, hi₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [heval_lin]
      rcases zmod_two_eq_zero_or_one ((b i₀ : Fin m → ZMod 2) ⬝ᵥ (x - p₀)) with h0 | h1
      · exact False.elim (hi₀ h0)
      · rw [h1, sub_self]
  have hmem_d : flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) ∈
      reedMullerCode (ZMod 2) (d : ℤ) m := by
    rw [← heval_P]
    exact eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hP_deg
  exact reedMullerCode_mono (ZMod 2) hdim m hmem_d

/-- Every nonempty `(m - r)`-flat indicator belongs to `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem flatIndicator_mem_reedMullerCode_of_finrank {r m : ℕ} (hrm : r ≤ m)
    {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)} (hL : (L : Set (Fin m → ZMod 2)).Nonempty)
    (hdim : Module.finrank (ZMod 2) L.direction = m - r) :
    flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) ∈ reedMullerCode (ZMod 2) (r : ℤ) m :=
  flatIndicator_mem_reedMullerCode_of_finrank_le hL (by rw [hdim]; omega)

end BinaryFlats

/-! ### 3. Coordinate affine subspaces (`coordOneFlat` and `coordZeroFlat`) -/

section CoordinateFlats

/-- Coordinate affine subspace `{x : Fin m → ZMod 2 | ∀ j ∈ S, x j = b j}` fixing coordinates in
`S` to `b`. -/
def coordAffineSubspace {m : ℕ} (S : Finset (Fin m)) (b : Fin m → ZMod 2) :
    AffineSubspace (ZMod 2) (Fin m → ZMod 2) where
  carrier := {x | ∀ j ∈ S, x j = b j}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ j hj := by
    simp [vsub_eq_sub, vadd_eq_add, hp₁ j hj, hp₂ j hj, hp₃ j hj]

/-- Definitional carrier formula for `TauCeti.coordAffineSubspace`. -/
theorem coordAffineSubspace_def {m : ℕ} (S : Finset (Fin m)) (b : Fin m → ZMod 2) :
    (coordAffineSubspace S b : Set (Fin m → ZMod 2)) = {x | ∀ j ∈ S, x j = b j} :=
  (rfl)

/-- Coercion of `coordAffineSubspace S b` to a set. -/
@[simp]
theorem coe_coordAffineSubspace {m : ℕ} (S : Finset (Fin m)) (b : Fin m → ZMod 2) :
    (coordAffineSubspace S b : Set (Fin m → ZMod 2)) = {x | ∀ j ∈ S, x j = b j} :=
  (rfl)

/-- Membership criterion for `coordAffineSubspace S b`. -/
@[simp, grind =]
theorem mem_coordAffineSubspace_iff {m : ℕ} {S : Finset (Fin m)} {b x : Fin m → ZMod 2} :
    x ∈ coordAffineSubspace S b ↔ ∀ j ∈ S, x j = b j :=
  (Iff.rfl)

/-- Every `coordAffineSubspace S b` is nonempty (it contains `b`). -/
theorem coordAffineSubspace_nonempty {m : ℕ} (S : Finset (Fin m)) (b : Fin m → ZMod 2) :
    (coordAffineSubspace S b : Set (Fin m → ZMod 2)).Nonempty :=
  ⟨b, fun _ _ ↦ rfl⟩

/-- The direction of `coordAffineSubspace S b` has dimension `m - #S`. -/
@[simp]
theorem finrank_direction_coordAffineSubspace {m : ℕ} (S : Finset (Fin m)) (b : Fin m → ZMod 2) :
    Module.finrank (ZMod 2) (coordAffineSubspace S b).direction = m - #S := by
  let e : (coordAffineSubspace S b).direction ≃ₗ[ZMod 2] ({j : Fin m // j ∉ S} → ZMod 2) :=
    { toFun := fun v j ↦ v.val j.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦ ⟨fun j ↦ if hj : j ∈ S then 0 else g ⟨j, hj⟩, by
        rw [← AffineSubspace.vadd_mem_iff_mem_direction _
          (show b ∈ coordAffineSubspace S b from fun _ _ ↦ rfl)]
        intro j hj; simp [hj]⟩
      left_inv := fun v ↦ by
        ext j
        by_cases hj : j ∈ S
        · have hv := v.property
          rw [← AffineSubspace.vadd_mem_iff_mem_direction _
            (show b ∈ coordAffineSubspace S b from fun _ _ ↦ rfl),
            mem_coordAffineSubspace_iff] at hv
          have hvj := hv j hj
          simp only [vadd_eq_add, Pi.add_apply] at hvj
          have hv0 : v.val j = 0 := by simpa using congrArg (· - b j) hvj
          simp [hj, hv0]
        · simp [hj]
      right_inv := fun g ↦ by ext j; simp [j.property] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe]

/-- Coordinate flat `{x : Fin m → ZMod 2 | ∀ j ∈ S, x j = 1}`. -/
def coordOneFlat {m : ℕ} (S : Finset (Fin m)) : AffineSubspace (ZMod 2) (Fin m → ZMod 2) :=
  coordAffineSubspace S 1

/-- Definitional formula for `TauCeti.coordOneFlat`. -/
theorem coordOneFlat_def {m : ℕ} (S : Finset (Fin m)) :
    coordOneFlat S = coordAffineSubspace S 1 :=
  (rfl)

/-- Coercion of `coordOneFlat S` to a set. -/
@[simp]
theorem coe_coordOneFlat {m : ℕ} (S : Finset (Fin m)) :
    (coordOneFlat S : Set (Fin m → ZMod 2)) = {x | ∀ j ∈ S, x j = 1} :=
  (rfl)

/-- Membership criterion for `coordOneFlat S`. -/
@[simp, grind =]
theorem mem_coordOneFlat_iff {m : ℕ} {S : Finset (Fin m)} {x : Fin m → ZMod 2} :
    x ∈ coordOneFlat S ↔ ∀ j ∈ S, x j = 1 :=
  (Iff.rfl)

/-- The direction of `coordOneFlat S` has dimension `m - #S`. -/
@[simp]
theorem finrank_direction_coordOneFlat {m : ℕ} (S : Finset (Fin m)) :
    Module.finrank (ZMod 2) (coordOneFlat S).direction = m - #S :=
  finrank_direction_coordAffineSubspace S 1

/-- Coordinate flat `{x : Fin m → ZMod 2 | ∀ j ∈ T, x j = 0}`. -/
def coordZeroFlat {m : ℕ} (T : Finset (Fin m)) : AffineSubspace (ZMod 2) (Fin m → ZMod 2) :=
  coordAffineSubspace T 0

/-- Definitional formula for `TauCeti.coordZeroFlat`. -/
theorem coordZeroFlat_def {m : ℕ} (T : Finset (Fin m)) :
    coordZeroFlat T = coordAffineSubspace T 0 :=
  (rfl)

/-- Coercion of `coordZeroFlat T` to a set. -/
@[simp]
theorem coe_coordZeroFlat {m : ℕ} (T : Finset (Fin m)) :
    (coordZeroFlat T : Set (Fin m → ZMod 2)) = {x | ∀ j ∈ T, x j = 0} :=
  (rfl)

/-- Membership criterion for `coordZeroFlat T`. -/
@[simp, grind =]
theorem mem_coordZeroFlat_iff {m : ℕ} {T : Finset (Fin m)} {x : Fin m → ZMod 2} :
    x ∈ coordZeroFlat T ↔ ∀ j ∈ T, x j = 0 :=
  (Iff.rfl)

/-- The direction of `coordZeroFlat T` has dimension `m - #T`. -/
@[simp]
theorem finrank_direction_coordZeroFlat {m : ℕ} (T : Finset (Fin m)) :
    Module.finrank (ZMod 2) (coordZeroFlat T).direction = m - #T :=
  finrank_direction_coordAffineSubspace T 0

end CoordinateFlats

/-! ### 4. Binary Plotkin $(u \mid u + v)$ decomposition -/

section PlotkinDecomposition

/-- Left half `x ↦ f (Fin.cons 0 x)` of a binary word on `Fin (m + 1) → ZMod 2`. -/
def rmSplit₀ {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ f (Fin.cons 0 x)

/-- Definitional formula for `TauCeti.rmSplit₀`. -/
theorem rmSplit₀_def {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    rmSplit₀ f = fun x ↦ f (Fin.cons 0 x) :=
  (rfl)

/-- Evaluation formula for `TauCeti.rmSplit₀`. -/
@[simp, grind =]
theorem rmSplit₀_apply {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    rmSplit₀ f x = f (Fin.cons 0 x) :=
  (rfl)

/-- `rmSplit₀` sends `0` to `0`. -/
@[simp]
theorem rmSplit₀_zero {m : ℕ} :
    rmSplit₀ (0 : (Fin (m + 1) → ZMod 2) → ZMod 2) = 0 :=
  (rfl)

/-- `rmSplit₀` distributes over addition. -/
@[simp]
theorem rmSplit₀_add {m : ℕ} (f g : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    rmSplit₀ (f + g) = rmSplit₀ f + rmSplit₀ g :=
  (rfl)

/-- Right half `x ↦ f (Fin.cons 1 x)` of a binary word on `Fin (m + 1) → ZMod 2`. -/
def rmSplit₁ {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ f (Fin.cons 1 x)

/-- Definitional formula for `TauCeti.rmSplit₁`. -/
theorem rmSplit₁_def {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    rmSplit₁ f = fun x ↦ f (Fin.cons 1 x) :=
  (rfl)

/-- Evaluation formula for `TauCeti.rmSplit₁`. -/
@[simp, grind =]
theorem rmSplit₁_apply {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    rmSplit₁ f x = f (Fin.cons 1 x) :=
  (rfl)

/-- `rmSplit₁` sends `0` to `0`. -/
@[simp]
theorem rmSplit₁_zero {m : ℕ} :
    rmSplit₁ (0 : (Fin (m + 1) → ZMod 2) → ZMod 2) = 0 :=
  (rfl)

/-- `rmSplit₁` distributes over addition. -/
@[simp]
theorem rmSplit₁_add {m : ℕ} (f g : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    rmSplit₁ (f + g) = rmSplit₁ f + rmSplit₁ g :=
  (rfl)

private lemma split_reconstruct {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (x : Fin (m + 1) → ZMod 2) :
    f x = rmSplit₀ f (Fin.tail x) + x 0 * (rmSplit₀ f + rmSplit₁ f) (Fin.tail x) := by
  have hx := Fin.cons_self_tail x
  rcases zmod_two_eq_zero_or_one (x 0) with h0 | h1
  · conv_lhs => rw [← hx, h0]
    simp [h0]
  · conv_lhs => rw [← hx, h1]
    simp only [h1, one_mul, Pi.add_apply, rmSplit₀_apply, rmSplit₁_apply]
    rw [← add_assoc, zmod_two_add_self, zero_add]

private lemma split_reconstruct_ite {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (x : Fin (m + 1) → ZMod 2) :
    f x = if x 0 = 0 then rmSplit₀ f (Fin.tail x) else rmSplit₁ f (Fin.tail x) := by
  rw [split_reconstruct f x]
  rcases zmod_two_eq_zero_or_one (x 0) with h0 | h1
  · simp [h0]
  · simp only [h1, one_ne_zero, ↓reduceIte, one_mul, Pi.add_apply]
    rw [← add_assoc, zmod_two_add_self, zero_add]

/-- **Binary Plotkin $(u \mid u + v)$ recursion** for $\mathcal{R}_2(r, m + 1)$: for every
`r : ℤ`, `f ∈ reedMullerCode (ZMod 2) r (m + 1)` if and only if
`rmSplit₀ f ∈ reedMullerCode (ZMod 2) r m` and
`rmSplit₀ f + rmSplit₁ f ∈ reedMullerCode (ZMod 2) (r - 1) m`. -/
theorem mem_reedMullerCode_succ_iff {m : ℕ} (r : ℤ)
    (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    f ∈ reedMullerCode (ZMod 2) r (m + 1) ↔
      rmSplit₀ f ∈ reedMullerCode (ZMod 2) r m ∧
        (rmSplit₀ f + rmSplit₁ f) ∈ reedMullerCode (ZMod 2) (r - 1) m := by
  constructor
  · intro hf
    rw [reedMullerCode_def] at hf
    refine Submodule.span_induction ?_ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      (fun g₁ g₂ _ _ ⟨h0₁, h1₁⟩ ⟨h0₂, h1₂⟩ ↦ ⟨by simpa using Submodule.add_mem _ h0₁ h0₂, by
        have heq : rmSplit₀ (g₁ + g₂) + rmSplit₁ (g₁ + g₂) =
            (rmSplit₀ g₁ + rmSplit₁ g₁) + (rmSplit₀ g₂ + rmSplit₁ g₂) := by
          ext x; simp; ring
        rw [heq]
        exact Submodule.add_mem _ h1₁ h1₂⟩)
      (fun c g _ ⟨h0, h1⟩ ↦ by
        rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp [h0, h1]) hf
    rintro _ ⟨i, hi, rfl⟩
    rcases mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
    have hi0_lt : i 0 < 2 := by simpa [ZMod.card] using hilt 0
    have hitail_lt : ∀ j : Fin m, Fin.tail i j < 2 := fun j ↦ by
      simpa [ZMod.card, Fin.tail] using hilt j.succ
    have hsum_split : ∑ j : Fin (m + 1), i j = i 0 + ∑ j : Fin m, Fin.tail i j := by
      rw [Fin.sum_univ_succ]; rfl
    have hsplit₀ : rmSplit₀ (monomialFun (ZMod 2) i) =
        (0 : ZMod 2) ^ i 0 • monomialFun (ZMod 2) (Fin.tail i) := by
      ext x
      rw [rmSplit₀_apply, Pi.smul_apply, smul_eq_mul, monomialFun_apply, monomialFun_apply,
        Fin.prod_univ_succ, Fin.cons_zero]
      simp [Fin.tail]
    have hsplit₁ : rmSplit₁ (monomialFun (ZMod 2) i) =
        monomialFun (ZMod 2) (Fin.tail i) := by
      ext x
      rw [rmSplit₁_apply, monomialFun_apply, monomialFun_apply, Fin.prod_univ_succ, Fin.cons_zero,
        one_pow, one_mul]
      simp [Fin.tail]
    rcases Nat.eq_zero_or_pos (i 0) with h0 | hpos
    · rw [h0, pow_zero, one_smul] at hsplit₀
      refine ⟨hsplit₀ ▸ monomialFun_mem_reedMullerCode (ZMod 2)
        ((mem_reducedExponents_iff.mpr (by simpa [ZMod.card] using hitail_lt))) ?_, ?_⟩
      · have hle : (∑ j : Fin m, (Fin.tail i j : ℤ)) ≤ ∑ j : Fin (m + 1), (i j : ℤ) := by
          rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_split]; omega
        exact hle.trans hisum
      · have hsum0 : rmSplit₀ (monomialFun (ZMod 2) i) + rmSplit₁ (monomialFun (ZMod 2) i) = 0 := by
          rw [hsplit₀, hsplit₁]; ext x; exact zmod_two_add_self _
        rw [hsum0]; exact Submodule.zero_mem _
    · have h1 : i 0 = 1 := by omega
      rw [h1, pow_one, zero_smul] at hsplit₀
      refine ⟨hsplit₀ ▸ Submodule.zero_mem _, ?_⟩
      rw [hsplit₀, hsplit₁, zero_add]
      refine monomialFun_mem_reedMullerCode (ZMod 2)
        ((mem_reducedExponents_iff.mpr (by simpa [ZMod.card] using hitail_lt))) ?_
      have hcast : (∑ j : Fin (m + 1), (i j : ℤ)) =
          (1 : ℤ) + ∑ j : Fin m, (Fin.tail i j : ℤ) := by
        rw [← Nat.cast_sum, hsum_split, h1, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      omega
  · rintro ⟨hu, hv⟩
    let lift₀ : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
      { toFun := fun g x ↦ g (Fin.tail x)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let lift₁ : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
      { toFun := fun g x ↦ x 0 * g (Fin.tail x)
        map_add' := fun g₁ g₂ ↦ by ext x; simp [mul_add]
        map_smul' := fun c g ↦ by ext x; simp [mul_left_comm] }
    have hmem₀ : lift₀ (rmSplit₀ f) ∈ reedMullerCode (ZMod 2) r (m + 1) := by
      rw [reedMullerCode_def] at hu
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hu
      rintro _ ⟨i, hi, rfl⟩
      rcases mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
      have heq : lift₀ (monomialFun (ZMod 2) i) = monomialFun (ZMod 2) (Fin.cons 0 i) := by
        ext x
        simp only [lift₀, LinearMap.coe_mk, AddHom.coe_mk, monomialFun_apply, Fin.prod_univ_succ,
          Fin.cons_zero, pow_zero, one_mul, Fin.cons_succ]
        rfl
      rw [heq]
      refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
      · rw [mem_reducedExponents_iff, ZMod.card]
        exact Fin.cases (by simp) (fun j ↦ by simpa [ZMod.card] using hilt j)
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simpa [Fin.cons_succ] using hisum
    have hmem₁ : lift₁ (rmSplit₀ f + rmSplit₁ f) ∈ reedMullerCode (ZMod 2) r (m + 1) := by
      rw [reedMullerCode_def] at hv
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
      rintro _ ⟨i, hi, rfl⟩
      rcases mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
      have heq : lift₁ (monomialFun (ZMod 2) i) = monomialFun (ZMod 2) (Fin.cons 1 i) := by
        ext x
        simp only [lift₁, LinearMap.coe_mk, AddHom.coe_mk, monomialFun_apply, Fin.prod_univ_succ,
          Fin.cons_zero, pow_one, Fin.cons_succ]
        rfl
      rw [heq]
      refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
      · rw [mem_reducedExponents_iff, ZMod.card]
        exact Fin.cases (by simp) (fun j ↦ by simpa [ZMod.card] using hilt j)
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, Nat.cast_one]
        omega
    have hf_eq : f = lift₀ (rmSplit₀ f) + lift₁ (rmSplit₀ f + rmSplit₁ f) :=
      funext (split_reconstruct f)
    rw [hf_eq]
    exact Submodule.add_mem _ hmem₀ hmem₁

/-- The Hamming norm on `Fin (m + 1) → ZMod 2` splits as the sum of the Hamming norms of
`rmSplit₀ f` and `rmSplit₁ f`. -/
theorem hammingNorm_eq_add_split {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    hammingNorm f = hammingNorm (rmSplit₀ f) + hammingNorm (rmSplit₁ f) := by
  let e : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun x ↦ (x 0, Fin.tail x)
      left_inv := fun p ↦ Prod.ext (by simp) (by ext k; simp [Fin.tail])
      right_inv := fun x ↦ Fin.cons_self_tail x }
  simp only [hammingNorm, Finset.card_filter]
  rw [← Fintype.sum_equiv e (fun p ↦ if f (e p) ≠ 0 then 1 else 0)
    (fun x ↦ if f x ≠ 0 then 1 else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hz2 : ∀ g : ZMod 2 → ℕ, (∑ b : ZMod 2, g b) = g 0 + g 1 := fun g ↦ by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  rw [hz2]
  simp only [e, Equiv.coe_fn_mk, rmSplit₀_apply, rmSplit₁_apply]

end PlotkinDecomposition

/-! ### 5. Minimum weight, flat classification, and generation -/

section MinimumWeightAndFlats

private lemma exists_flat_combine_parallel {m : ℕ}
    {L₀ L₁ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hL₀ : (L₀ : Set (Fin m → ZMod 2)).Nonempty)
    (hL₁ : (L₁ : Set (Fin m → ZMod 2)).Nonempty) (hdir : L₀.direction = L₁.direction) :
    ∃ L : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2),
      (L : Set (Fin (m + 1) → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) L.direction = Module.finrank (ZMod 2) L₀.direction + 1 ∧
      ∀ x : Fin (m + 1) → ZMod 2, flatIndicator (ZMod 2) (L : Set (Fin (m + 1) → ZMod 2)) x =
        if x 0 = 0 then flatIndicator (ZMod 2) (L₀ : Set (Fin m → ZMod 2)) (Fin.tail x)
        else flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2)) (Fin.tail x) := by
  rcases hL₀ with ⟨p₀, hp₀⟩
  rcases hL₁ with ⟨p₁, hp₁⟩
  let a : Fin m → ZMod 2 := p₁ - p₀
  let φ : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun z ↦ Fin.tail z - z 0 • a
      map_add' := fun z₁ z₂ ↦ by
        ext j; simp only [Fin.tail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c z ↦ by
        ext j; simp only [Fin.tail, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let D : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2) := L₀.direction.comap φ
  let L : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2) := AffineSubspace.mk' (Fin.cons 0 p₀) D
  refine ⟨L, AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · let e : D ≃ₗ[ZMod 2] (ZMod 2 × L₀.direction) :=
      { toFun := fun z ↦ (z.val 0, ⟨φ z.val, z.property⟩)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp
        invFun := fun p ↦ ⟨Fin.cons p.1 (p.2.val + p.1 • a), by
          change φ (Fin.cons p.1 (p.2.val + p.1 • a)) ∈ L₀.direction
          have hφ : φ (Fin.cons p.1 (p.2.val + p.1 • a)) = p.2.val := by ext j; simp [φ]
          rw [hφ]; exact p.2.property⟩
        left_inv := fun z ↦ by
          ext j; refine Fin.cases (by simp) (fun k ↦ by simp [φ, Fin.tail]) j
        right_inv := fun p ↦ by ext <;> simp [φ] }
    rw [AffineSubspace.direction_mk', LinearEquiv.finrank_eq e, Module.finrank_prod,
      Module.finrank_self, add_comm]
  · intro x
    classical
    have hmem : x ∈ L ↔ (if x 0 = 0 then Fin.tail x ∈ L₀ else Fin.tail x ∈ L₁) := by
      change φ (x - Fin.cons 0 p₀) ∈ L₀.direction ↔ _
      have hφ : φ (x - Fin.cons 0 p₀) = Fin.tail x - p₀ - x 0 • a := by
        ext j; simp [φ, Fin.tail]
      rw [hφ]
      rcases zmod_two_eq_zero_or_one (x 0) with hx0 | hx1
      · simp only [hx0, ↓reduceIte, zero_smul, sub_zero]
        simpa [vsub_eq_sub] using
          AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ (Fin.tail x)
      · simp only [hx1, one_ne_zero, ↓reduceIte, one_smul]
        have hsub : Fin.tail x - p₀ - a = Fin.tail x - p₁ := by simp [a]
        rw [hsub, hdir]
        simpa [vsub_eq_sub] using
          AffineSubspace.vsub_right_mem_direction_iff_mem hp₁ (Fin.tail x)
    by_cases hx0 : x 0 = 0
    · by_cases hxL : Fin.tail x ∈ L₀
      · have hx_in : x ∈ L := hmem.mpr (by simp [hx0, hxL])
        simp [hx0, hxL, hx_in]
      · have hx_not : x ∉ L := fun h ↦ hxL (by simpa [hx0] using hmem.mp h)
        simp [hx0, hxL, hx_not]
    · by_cases hxL : Fin.tail x ∈ L₁
      · have hx_in : x ∈ L := hmem.mpr (by simp [hx0, hxL])
        simp [hx0, hxL, hx_in]
      · have hx_not : x ∉ L := fun h ↦ hxL (by simpa [hx0] using hmem.mp h)
        simp [hx0, hxL, hx_not]

private lemma exists_flat_embed_slice {m : ℕ} (b : ZMod 2)
    {L' : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hL' : (L' : Set (Fin m → ZMod 2)).Nonempty) :
    ∃ L : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2),
      (L : Set (Fin (m + 1) → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) L.direction = Module.finrank (ZMod 2) L'.direction ∧
      ∀ x : Fin (m + 1) → ZMod 2, flatIndicator (ZMod 2) (L : Set (Fin (m + 1) → ZMod 2)) x =
        if x 0 = b then flatIndicator (ZMod 2) (L' : Set (Fin m → ZMod 2)) (Fin.tail x) else 0 := by
  rcases hL' with ⟨p', hp'⟩
  let ι₀ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    { toFun := fun v ↦ Fin.cons 0 v
      map_add' := fun _ _ ↦ by ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j
      map_smul' := fun _ _ ↦ by ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j }
  have hi₀_inj : Function.Injective ι₀ := fun _ _ h ↦ by
    ext k; simpa [ι₀] using congrFun h k.succ
  let L : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2) :=
    AffineSubspace.mk' (Fin.cons b p') (L'.direction.map ι₀)
  refine ⟨L, AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact (Submodule.equivMapOfInjective ι₀ hi₀_inj L'.direction).symm.finrank_eq
  · intro x
    classical
    have hmem : x ∈ L ↔ x 0 = b ∧ Fin.tail x ∈ L' := by
      change x -ᵥ Fin.cons b p' ∈ L'.direction.map ι₀ ↔ _
      constructor
      · rintro ⟨v, hv, hvx⟩
        have hx0 : x 0 = b := by
          have h0 := congrFun hvx 0
          simp only [ι₀, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, vsub_eq_sub, Pi.sub_apply]
            at h0
          exact sub_eq_zero.mp h0.symm
        refine ⟨hx0, (AffineSubspace.vsub_right_mem_direction_iff_mem hp' (Fin.tail x)).mp ?_⟩
        have htail : v = Fin.tail x -ᵥ p' := by
          ext k; have hk := congrFun hvx k.succ; simpa [ι₀, Fin.tail, vsub_eq_sub] using hk
        exact htail ▸ hv
      · rintro ⟨hx0, hxt⟩
        refine ⟨Fin.tail x - p', AffineSubspace.vsub_mem_direction hxt hp', ?_⟩
        ext j; refine Fin.cases (by simp [ι₀, hx0]) (fun k ↦ by simp [ι₀, Fin.tail]) j
    by_cases hxb : x 0 = b
    · by_cases hxt : Fin.tail x ∈ L'
      · have hx_in : x ∈ L := hmem.mpr ⟨hxb, hxt⟩
        simp [hxb, hxt, hx_in]
      · have hx_not : x ∉ L := fun h ↦ hxt (hmem.mp h).2
        simp [hxb, hxt, hx_not]
    · have hx_not : x ∉ L := fun h ↦ hxb (hmem.mp h).1
      simp [hxb, hx_not]

private lemma direction_eq_of_disjoint_union_eq {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {L₀ L₁ L₂ : AffineSubspace (ZMod 2) V}
    (hL₀ : (L₀ : Set V).Nonempty) (hL₁ : (L₁ : Set V).Nonempty)
    (hdisj : (L₀ : Set V) ∩ L₁ = ∅) (hunion : (L₀ : Set V) ∪ L₁ = L₂) :
    L₀.direction = L₁.direction := by
  rcases hL₀ with ⟨p₀, hp₀⟩
  rcases hL₁ with ⟨p₁, hp₁⟩
  have hle₀ : L₀ ≤ L₂ := fun x hx ↦ by rw [← SetLike.mem_coe, ← hunion]; exact Or.inl hx
  have hle₁ : L₁ ≤ L₂ := fun x hx ↦ by rw [← SetLike.mem_coe, ← hunion]; exact Or.inr hx
  have hsub₀ : L₀.direction ≤ L₂.direction := AffineSubspace.direction_le hle₀
  have hsub₁ : L₁.direction ≤ L₂.direction := AffineSubspace.direction_le hle₁
  have hnot₀ : p₁ - p₀ ∉ L₀.direction := fun hmem ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj p₁
      ⟨by simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hp₀, hp₁⟩
  have hnot₁ : p₀ - p₁ ∉ L₁.direction := fun hmem ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj p₀
      ⟨hp₀, by simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hp₁⟩
  refine le_antisymm ?_ ?_
  · intro v hv
    have hv₂ : v +ᵥ p₁ ∈ (L₂ : Set V) :=
      AffineSubspace.vadd_mem_of_mem_direction (hsub₀ hv) (hle₁ hp₁)
    rw [← hunion] at hv₂
    rcases hv₂ with hp₁v₀ | hp₁v₁
    · exact False.elim (hnot₀ (by
        simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hp₁v₀
          (AffineSubspace.vadd_mem_of_mem_direction hv hp₀)))
    · simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hp₁v₁ hp₁
  · intro v hv
    have hv₂ : v +ᵥ p₀ ∈ (L₂ : Set V) :=
      AffineSubspace.vadd_mem_of_mem_direction (hsub₁ hv) (hle₀ hp₀)
    rw [← hunion] at hv₂
    rcases hv₂ with hp₀v₀ | hp₀v₁
    · simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hp₀v₀ hp₀
    · exact False.elim (hnot₁ (by
        simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hp₀v₁
          (AffineSubspace.vadd_mem_of_mem_direction hv hp₁)))

/-- Every nonzero codeword `c ∈ reedMullerCode (ZMod 2) (r : ℤ) m` with `r ≤ m` has Hamming weight
at least `2 ^ (m - r)`. -/
theorem le_hammingNorm_of_mem_reedMullerCode_zmod_two {r m : ℕ} (hrm : r ≤ m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMullerCode (ZMod 2) (r : ℤ) m) (hc0 : c ≠ 0) :
    2 ^ (m - r) ≤ hammingNorm c := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simpa using Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc0)
  | succ m ih =>
    by_cases htop : r = m + 1
    · subst htop
      simpa using Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc0)
    · have hrm' : r ≤ m := by omega
      obtain ⟨hu, hv⟩ := (mem_reedMullerCode_succ_iff (r : ℤ) c).mp hc
      have hwt := hammingNorm_eq_add_split c
      set u := rmSplit₀ c
      set w := rmSplit₁ c
      set v := u + w
      by_cases hv0 : v = 0
      · have hwu : w = u := by
          ext x; exact (zmod_two_add_eq_zero_iff (u x) (w x)).mp (congrFun hv0 x)
        have hu0 : u ≠ 0 := fun h ↦ hc0 (funext fun x ↦ by
          rw [split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
            show rmSplit₁ c = w from rfl, hwu, h]; simp)
        have ihu := ih hrm' hu hu0
        have hpow : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := by
          rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ']
        rw [hpow, hwt, hwu, ← two_mul]
        exact Nat.mul_le_mul_left 2 ihu
      · have hr_pos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := by omega
          subst hr0'
          rw [Nat.cast_zero, zero_sub, reedMullerCode_neg_one] at hv
          exact hv0 ((Submodule.mem_bot _).mp hv)
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hv' : v ∈ reedMullerCode (ZMod 2) (r' : ℤ) m := by
          simpa [Nat.cast_add, Nat.cast_one] using hv
        have ihv := ih (by omega) hv' hv0
        have hv_eq : v = u + w := rfl
        have htri := hammingNorm_add_add_two_mul_card_support_inter u w
        rw [← hv_eq] at htri
        have hpow : 2 ^ (m + 1 - (r' + 1)) = 2 ^ (m - r') := by congr 1; omega
        rw [hpow]
        omega

/-- **Minimum distance of binary Reed–Muller codes**: for `r ≤ m`, the minimum Hamming distance of
`reedMullerCode (ZMod 2) (r : ℤ) m` equals `2 ^ (m - r)`. -/
@[simp]
theorem hammingMinDist_reedMullerCode_zmod_two {r m : ℕ} (hrm : r ≤ m) :
    Set.hammingMinDist
        (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 ^ (m - r) := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < r
  have hS_card : #S = r := by
    have hbij : S = Finset.univ.image (Fin.castLE hrm) := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hrm), Finset.card_univ,
      Fintype.card_fin]
  let L := coordZeroFlat S
  have hL_ne : (L : Set (Fin m → ZMod 2)).Nonempty := coordAffineSubspace_nonempty S 0
  have hL_dim : Module.finrank (ZMod 2) L.direction = m - r := by
    rw [show L = coordZeroFlat S from rfl, finrank_direction_coordZeroFlat, hS_card]
  let w := flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))
  have hw_mem : w ∈ reedMullerCode (ZMod 2) (r : ℤ) m :=
    flatIndicator_mem_reedMullerCode_of_finrank hrm hL_ne hL_dim
  have hw0 : w ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    have hz : (0 : Fin m → ZMod 2) ∈ L := fun _ _ ↦ rfl
    simp [w, hz] at h0
  have hne_bot : (reedMullerCode (ZMod 2) (r : ℤ) m).toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hmem' : w ∈ (reedMullerCode (ZMod 2) (r : ℤ) m).toAddSubgroup := hw_mem
    rw [hbot, AddSubgroup.mem_bot] at hmem'
    exact hw0 hmem'
  have hw_norm : hammingNorm w = 2 ^ (m - r) := by
    rw [hammingNorm_flatIndicator, ncard_affineSubspace_eq_pow_finrank_direction hL_ne, hL_dim]
  refine le_antisymm ?_ ?_
  · rw [← hw_norm]
    exact Set.hammingMinDist_le_hammingNorm (reedMullerCode (ZMod 2) (r : ℤ) m).zero_mem hw_mem hw0
  · exact (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun c hc hc0 ↦
      le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm hc hc0

private lemma mem_reedMullerCode_and_hammingNorm_eq_imp :
    ∀ {m r : ℕ}, r ≤ m → ∀ c : (Fin m → ZMod 2) → ZMod 2,
      c ∈ reedMullerCode (ZMod 2) (r : ℤ) m → hammingNorm c = 2 ^ (m - r) →
        ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
          (L : Set (Fin m → ZMod 2)).Nonempty ∧
            Module.finrank (ZMod 2) L.direction = m - r ∧
            c = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))
  | 0, r, hrm, c, _, hwt => by
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [Nat.sub_self, pow_zero] at hwt
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hwt
    have hval : c Fin.elim0 = 1 := by
      rcases zmod_two_eq_zero_or_one (c Fin.elim0) with h0 | h1
      · exact False.elim (hc0 (funext fun x ↦ Subsingleton.elim x Fin.elim0 ▸ h0))
      · exact h1
    refine ⟨⊤, ⟨Fin.elim0, Set.mem_univ _⟩, ?_, ?_⟩
    · rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    · ext x; rw [Subsingleton.elim x Fin.elim0, hval]; simp
  | m + 1, r, hrm, c, hc, hwt => by
    by_cases htop : r = m + 1
    · subst htop
      rw [Nat.sub_self, pow_zero] at hwt
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hwt
      have hcp : c p = 1 := by
        have hmem : p ∈ Finset.univ.filter fun x ↦ c x ≠ 0 := by rw [hp]; simp
        rcases zmod_two_eq_zero_or_one (c p) with h0 | h1
        · exact False.elim ((Finset.mem_filter.mp hmem).2 h0)
        · exact h1
      refine ⟨({p} : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2)),
        ⟨p, AffineSubspace.mem_singleton p⟩, by simp, ?_⟩
      ext x
      classical
      rw [AffineSubspace.coe_singleton, flatIndicator_apply]
      by_cases hxp : x = p
      · subst hxp; simp [hcp]
      · have hnot : x ∉ Finset.univ.filter fun y ↦ c y ≠ 0 := by
          rw [hp, Finset.mem_singleton]
          exact hxp
        have hcx : c x = 0 := by simpa using hnot
        simp [hxp, hcx]
    · have hrm' : r ≤ m := by omega
      obtain ⟨hu, hv⟩ := (mem_reedMullerCode_succ_iff (r : ℤ) c).mp hc
      have hwt_split := hammingNorm_eq_add_split c
      set u := rmSplit₀ c
      set w := rmSplit₁ c
      set v := u + w
      have hpow : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := by
        rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ']
      rw [hpow] at hwt
      by_cases hv0 : v = 0
      · have hwu : w = u := by
          ext x; exact (zmod_two_add_eq_zero_iff (u x) (w x)).mp (congrFun hv0 x)
        have hu_wt : hammingNorm u = 2 ^ (m - r) := by
          have : hammingNorm u + hammingNorm u = 2 * 2 ^ (m - r) := by
            rw [← hwt, hwt_split, hwu]
          omega
        obtain ⟨L₀, hL₀, hdim₀, hu_eq⟩ :=
          mem_reedMullerCode_and_hammingNorm_eq_imp hrm' u hu hu_wt
        obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_combine_parallel hL₀ hL₀ rfl
        refine ⟨L, hL, by rw [hdim, hdim₀]; omega, funext fun x ↦ ?_⟩
        rw [hL_eq x, split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
          show rmSplit₁ c = w from rfl, hwu, hu_eq]
      · have hr_pos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := by omega
          subst hr0'
          rw [Nat.cast_zero, zero_sub, reedMullerCode_neg_one] at hv
          exact hv0 ((Submodule.mem_bot _).mp hv)
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hv_mem : v ∈ reedMullerCode (ZMod 2) (r' : ℤ) m := by
          simpa [Nat.cast_add, Nat.cast_one] using hv
        have hpow' : 2 * 2 ^ (m - (r' + 1)) = 2 ^ (m - r') := by
          rw [← pow_succ', show m - (r' + 1) + 1 = m - r' by omega]
        by_cases hu0 : u = 0
        · have hvw : v = w := by simp [v, hu0]
          have hw_wt : hammingNorm w = 2 ^ (m - r') := by
            have : hammingNorm u = 0 := by simp [hu0]
            rw [← hpow']; omega
          obtain ⟨L₁, hL₁, hdim₁, hw_eq⟩ :=
            mem_reedMullerCode_and_hammingNorm_eq_imp (by omega) w (hvw ▸ hv_mem) hw_wt
          obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_embed_slice 1 hL₁
          refine ⟨L, hL, by rw [hdim, hdim₁]; omega, funext fun x ↦ ?_⟩
          rw [hL_eq x, split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
            show rmSplit₁ c = w from rfl, hu0, hw_eq]
          rcases zmod_two_eq_zero_or_one (x 0) with hx0 | hx0 <;> simp [hx0]
        · by_cases hw0 : w = 0
          · have hvu : v = u := by simp [v, hw0]
            have hu_wt : hammingNorm u = 2 ^ (m - r') := by
              have : hammingNorm w = 0 := by simp [hw0]
              rw [← hpow']; omega
            obtain ⟨L₀, hL₀, hdim₀, hu_eq⟩ :=
              mem_reedMullerCode_and_hammingNorm_eq_imp (by omega) u (hvu ▸ hv_mem) hu_wt
            obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_embed_slice 0 hL₀
            refine ⟨L, hL, by rw [hdim, hdim₀]; omega, funext fun x ↦ ?_⟩
            rw [hL_eq x, split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
              show rmSplit₁ c = w from rfl, hw0, hu_eq]
            simp
          · have hw_mem : w ∈ reedMullerCode (ZMod 2) ((r' + 1 : ℕ) : ℤ) m := by
              have hv_le : v ∈ reedMullerCode (ZMod 2) ((r' + 1 : ℕ) : ℤ) m :=
                reedMullerCode_mono (ZMod 2) (by omega) m hv_mem
              have hadd : w = u + v := by
                ext x; simp only [v, Pi.add_apply]
                rw [← add_assoc, zmod_two_add_self (u x), zero_add]
              rw [hadd]; exact Submodule.add_mem _ hu hv_le
            have hu_ge := le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm' hu hu0
            have hw_ge := le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm' hw_mem hw0
            have hu_wt : hammingNorm u = 2 ^ (m - (r' + 1)) := by omega
            have hw_wt : hammingNorm w = 2 ^ (m - (r' + 1)) := by omega
            obtain ⟨L₀, hL₀, hdim₀, hu_eq⟩ :=
              mem_reedMullerCode_and_hammingNorm_eq_imp hrm' u hu hu_wt
            obtain ⟨L₁, hL₁, hdim₁, hw_eq⟩ :=
              mem_reedMullerCode_and_hammingNorm_eq_imp hrm' w hw_mem hw_wt
            have hv_eq_uw : v = u + w := rfl
            have htri := hammingNorm_add_add_two_mul_card_support_inter u w
            rw [← hv_eq_uw] at htri
            have hv_ge := le_hammingNorm_of_mem_reedMullerCode_zmod_two (by omega) hv_mem hv0
            have hv_wt : hammingNorm v = 2 ^ (m - r') := by rw [← hpow'] at hv_ge ⊢; omega
            have hinter_card : (Finset.univ.filter fun y ↦ u y ≠ 0 ∧ w y ≠ 0).card = 0 := by
              rw [← hpow'] at hv_wt; omega
            have hdisj : (L₀ : Set (Fin m → ZMod 2)) ∩ L₁ = ∅ := by
              rw [Set.eq_empty_iff_forall_notMem]
              rintro y ⟨hy₀, hy₁⟩
              have hmem_f : y ∈ Finset.univ.filter fun y ↦ u y ≠ 0 ∧ w y ≠ 0 := by
                rw [Finset.mem_filter, hu_eq, hw_eq]; simp [hy₀, hy₁]
              rw [Finset.card_eq_zero.mp hinter_card] at hmem_f
              exact Finset.notMem_empty y hmem_f
            obtain ⟨L₂, _, _, hv_eq⟩ :=
              mem_reedMullerCode_and_hammingNorm_eq_imp (by omega) v hv_mem hv_wt
            have hunion : (L₀ : Set (Fin m → ZMod 2)) ∪ L₁ = L₂ := by
              have hsymm : symmDiff (L₀ : Set (Fin m → ZMod 2)) L₁ = L₂ := by
                apply flatIndicator_injective (ZMod 2) (Fin m → ZMod 2)
                rw [← flatIndicator_add_zmod_two, ← hu_eq, ← hw_eq, ← hv_eq]
              rw [← hsymm]; ext y; simp only [Set.mem_union, Set.mem_symmDiff]
              exact ⟨fun h ↦ h.elim (fun hy₀ ↦ Or.inl ⟨hy₀, fun hy₁ ↦
                Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hy₀, hy₁⟩⟩) (fun hy₁ ↦
                Or.inr ⟨hy₁, fun hy₀ ↦ Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hy₀, hy₁⟩⟩),
                fun h ↦ h.elim (fun hy ↦ Or.inl hy.1) (fun hy ↦ Or.inr hy.1)⟩
            have hdir := direction_eq_of_disjoint_union_eq hL₀ hL₁ hdisj hunion
            obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_combine_parallel hL₀ hL₁ hdir
            refine ⟨L, hL, by rw [hdim, hdim₀]; omega, funext fun x ↦ ?_⟩
            rw [hL_eq x, split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
              show rmSplit₁ c = w from rfl, hu_eq, hw_eq]

/-- **Classification of minimum-weight codewords**: for `r ≤ m`, a binary word
`c : (Fin m → ZMod 2) → ZMod 2` belongs to `reedMullerCode (ZMod 2) (r : ℤ) m` and has Hamming
weight `2 ^ (m - r)` if and only if `c` is the incidence vector of a nonempty `(m - r)`-flat in
`Fin m → ZMod 2`. -/
theorem mem_reedMullerCode_and_hammingNorm_eq_iff {r m : ℕ} (hrm : r ≤ m)
    (c : (Fin m → ZMod 2) → ZMod 2) :
    (c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧ hammingNorm c = 2 ^ (m - r)) ↔
      ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
          Module.finrank (ZMod 2) L.direction = m - r ∧
          c = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) := by
  refine ⟨fun ⟨hc, hwt⟩ ↦ mem_reedMullerCode_and_hammingNorm_eq_imp hrm c hc hwt, ?_⟩
  rintro ⟨L, hL, hdim, rfl⟩
  refine ⟨flatIndicator_mem_reedMullerCode_of_finrank hrm hL hdim, ?_⟩
  rw [hammingNorm_flatIndicator, ncard_affineSubspace_eq_pow_finrank_direction hL, hdim]

private lemma reedMullerCode_le_span_flatIndicator :
    ∀ {m r : ℕ}, r ≤ m →
      reedMullerCode (ZMod 2) (r : ℤ) m ≤
        Submodule.span (ZMod 2)
          {c : (Fin m → ZMod 2) → ZMod 2 |
            ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
              (L : Set (Fin m → ZMod 2)).Nonempty ∧
                Module.finrank (ZMod 2) L.direction = m - r ∧
                c = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))}
  | 0, r, hrm, f, _ => by
    have hr0 : r = 0 := by omega
    subst hr0
    have hf_eq : f = f Fin.elim0 •
        flatIndicator (ZMod 2) ((⊤ : AffineSubspace (ZMod 2) (Fin 0 → ZMod 2)) : Set _) := by
      ext x; rw [Subsingleton.elim x Fin.elim0]; simp
    rw [hf_eq]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⊤, ⟨Fin.elim0, Set.mem_univ _⟩, ?_, rfl⟩)
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  | m + 1, r, hrm, f, hf => by
    by_cases htop : r = m + 1
    · subst htop
      have hf_eq : f = ∑ p : Fin (m + 1) → ZMod 2,
          f p • flatIndicator (ZMod 2)
            (({p} : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2)) : Set _) := by
        ext x; classical
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AffineSubspace.coe_singleton,
          flatIndicator_apply, Set.mem_singleton_iff]
        rw [Fintype.sum_eq_single x (fun p hp ↦ by simp [Ne.symm hp])]; simp
      rw [hf_eq]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨{p}, ⟨p, AffineSubspace.mem_singleton p⟩, by simp, rfl⟩)
    · have hrm' : r ≤ m := by omega
      obtain ⟨hu, hv⟩ := (mem_reedMullerCode_succ_iff (r : ℤ) f).mp hf
      let S_flat (k n : ℕ) : Set ((Fin n → ZMod 2) → ZMod 2) :=
        {c | ∃ L : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
          (L : Set (Fin n → ZMod 2)).Nonempty ∧
            Module.finrank (ZMod 2) L.direction = n - k ∧
            c = flatIndicator (ZMod 2) (L : Set (Fin n → ZMod 2))}
      let liftEven : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2]
          ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
        { toFun := fun g x ↦ g (Fin.tail x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let liftOdd : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2]
          ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
        { toFun := fun g x ↦ if x 0 = 1 then g (Fin.tail x) else 0
          map_add' := fun g₁ g₂ ↦ by ext x; by_cases hx : x 0 = 1 <;> simp [hx]
          map_smul' := fun c g ↦ by ext x; by_cases hx : x 0 = 1 <;> simp [hx] }
      have hf_eq : f = liftEven (rmSplit₀ f) + liftOdd (rmSplit₀ f + rmSplit₁ f) := by
        ext x; rw [split_reconstruct f x]
        rcases zmod_two_eq_zero_or_one (x 0) with hx | hx <;> simp [liftEven, liftOdd, hx]
      have hmem_even : liftEven (rmSplit₀ f) ∈ Submodule.span (ZMod 2) (S_flat r (m + 1)) := by
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
          (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
          (reedMullerCode_le_span_flatIndicator hrm' hu)
        rintro _ ⟨L₀, hL₀, hdim₀, rfl⟩
        obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_combine_parallel hL₀ hL₀ rfl
        have heq : liftEven (flatIndicator (ZMod 2) (L₀ : Set (Fin m → ZMod 2))) =
            flatIndicator (ZMod 2) (L : Set (Fin (m + 1) → ZMod 2)) := by
          ext x; rw [hL_eq x]; by_cases hx0 : x 0 = 0 <;> simp [liftEven, hx0]
        rw [heq]; exact Submodule.subset_span ⟨L, hL, by rw [hdim, hdim₀]; omega, rfl⟩
      have hmem_odd : liftOdd (rmSplit₀ f + rmSplit₁ f) ∈
          Submodule.span (ZMod 2) (S_flat r (m + 1)) := by
        by_cases hr0 : r = 0
        · subst hr0; rw [Nat.cast_zero, zero_sub, reedMullerCode_neg_one] at hv
          rw [(Submodule.mem_bot _).mp hv, map_zero]; exact Submodule.zero_mem _
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          have hv_mem : rmSplit₀ f + rmSplit₁ f ∈ reedMullerCode (ZMod 2) (r' : ℤ) m := by
            simpa [Nat.cast_add, Nat.cast_one] using hv
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
            (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
            (reedMullerCode_le_span_flatIndicator (by omega) hv_mem)
          rintro _ ⟨L', hL', hdim', rfl⟩
          obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_embed_slice 1 hL'
          have heq : liftOdd (flatIndicator (ZMod 2) (L' : Set (Fin m → ZMod 2))) =
              flatIndicator (ZMod 2) (L : Set (Fin (m + 1) → ZMod 2)) := by
            ext x; rw [hL_eq x]; rfl
          rw [heq]; exact Submodule.subset_span ⟨L, hL, by rw [hdim, hdim']; omega, rfl⟩
      rw [hf_eq]; exact Submodule.add_mem _ hmem_even hmem_odd

/-- **Flat generation of binary Reed–Muller codes**: for `r ≤ m`,
`reedMullerCode (ZMod 2) (r : ℤ) m` is spanned over `ZMod 2` by the incidence vectors of nonempty
`(m - r)`-flats in `Fin m → ZMod 2`. -/
theorem reedMullerCode_eq_span_flatIndicator {r m : ℕ} (hrm : r ≤ m) :
    reedMullerCode (ZMod 2) (r : ℤ) m =
      Submodule.span (ZMod 2)
        {c : (Fin m → ZMod 2) → ZMod 2 |
          ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
            (L : Set (Fin m → ZMod 2)).Nonempty ∧
              Module.finrank (ZMod 2) L.direction = m - r ∧
              c = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))} := by
  refine le_antisymm (reedMullerCode_le_span_flatIndicator hrm) ?_
  rw [Submodule.span_le]
  rintro _ ⟨L, hL, hdim, rfl⟩
  exact flatIndicator_mem_reedMullerCode_of_finrank hrm hL hdim

end MinimumWeightAndFlats

/-! ### 6. Affine subspace intersection parity and coordinate flats -/

section SubspaceIntersectionParity

/-- The intersection `(L₁ : Set (Fin m → ZMod 2)) ∩ L₂` of two affine subspaces has cardinality
`0` or `2 ^ Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction`. -/
theorem ncard_affineSubspace_inter_eq_zero_or_two_pow {m : ℕ}
    (L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    ((L₁ : Set (Fin m → ZMod 2)) ∩ L₂).ncard = 0 ∨
      ((L₁ : Set (Fin m → ZMod 2)) ∩ L₂).ncard =
        2 ^ Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction := by
  simpa only [AffineSubspace.coe_inf] using
    ncard_affineSubspace_eq_zero_or_two_pow (L₁ ⊓ L₂)

/-- If `1 ≤ Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction`, then `((L₁ : Set _) ∩ L₂).ncard` is
even. -/
theorem even_ncard_affineSubspace_inter_of_one_le_finrank {m : ℕ}
    {L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hdim : 1 ≤ Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction) :
    Even ((L₁ : Set (Fin m → ZMod 2)) ∩ L₂).ncard := by
  rcases ncard_affineSubspace_inter_eq_zero_or_two_pow L₁ L₂ with h0 | hpow
  · rw [h0]; exact Even.zero
  · rw [hpow]; exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))

/-- If `1 ≤ Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction`, then the indicators of `L₁` and `L₂`
are Euclidean orthogonal over `ZMod 2`. -/
theorem dotProduct_flatIndicator_affineSubspace_eq_zero_of_one_le_finrank {m : ℕ}
    {L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hdim : 1 ≤ Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction) :
    flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (L₂ : Set (Fin m → ZMod 2)) = 0 := by
  rw [dotProduct_flatIndicator, ZMod.natCast_eq_zero_iff_even]
  exact even_ncard_affineSubspace_inter_of_one_le_finrank hdim

/-- If `1 ≤ Module.finrank (ZMod 2) (↥(L₁.direction ⊓ L₂.direction))`, then
`flatIndicator (ZMod 2) L₁` and `flatIndicator (ZMod 2) L₂` are Euclidean orthogonal over `ZMod 2`
(even without assuming `L₁` and `L₂` meet). -/
theorem dotProduct_flatIndicator_affineSubspace_eq_zero_of_one_le_finrank_inf_direction {m : ℕ}
    {L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hdim : 1 ≤ Module.finrank (ZMod 2) ↥(L₁.direction ⊓ L₂.direction)) :
    flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (L₂ : Set (Fin m → ZMod 2)) = 0 := by
  rcases AffineSubspace.eq_bot_or_nonempty (L₁ ⊓ L₂) with hbot | ⟨p, hp⟩
  · have hemp : (L₁ : Set (Fin m → ZMod 2)) ∩ L₂ = ∅ := by
      rw [← AffineSubspace.coe_inf, hbot, AffineSubspace.bot_coe]
    rw [dotProduct_flatIndicator, hemp, Set.ncard_empty, Nat.cast_zero]
  · refine dotProduct_flatIndicator_affineSubspace_eq_zero_of_one_le_finrank ?_
    change p ∈ L₁ ⊓ L₂ at hp
    rw [AffineSubspace.direction_inf_of_mem_inf hp]
    exact hdim

/-- Over `ZMod 2`, the monomial function `monomialFun (ZMod 2) (fun j ↦ if j ∈ S then 1 else 0)`
coincides with the incidence vector of `coordOneFlat S`. -/
theorem monomialFun_indicator_eq_flatIndicator_coordOneFlat {m : ℕ} (S : Finset (Fin m)) :
    monomialFun (ZMod 2) (fun j ↦ if j ∈ S then 1 else 0) =
      flatIndicator (ZMod 2) (coordOneFlat S : Set (Fin m → ZMod 2)) := by
  classical
  ext x
  rw [monomialFun_apply, flatIndicator_apply, coe_coordOneFlat, Set.mem_ofPred_eq]
  have hprod : (∏ j : Fin m, x j ^ (if j ∈ S then 1 else 0)) = ∏ j ∈ S, x j := by
    calc
      (∏ j : Fin m, x j ^ (if j ∈ S then 1 else 0)) =
          ∏ j : Fin m, if j ∈ S then x j else 1 :=
        Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ = (∏ j ∈ Finset.univ.filter (· ∈ S), if j ∈ S then x j else 1) *
            (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), if j ∈ S then x j else 1) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)
          (fun j ↦ if j ∈ S then x j else 1)).symm
      _ = ∏ j ∈ S, x j := by
        have hf : Finset.univ.filter (· ∈ S) = S := by ext j; simp
        have h1 : (∏ j ∈ Finset.univ.filter (· ∈ S), if j ∈ S then x j else 1) =
            ∏ j ∈ S, x j := by
          rw [hf]; exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]
        have h2 : (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), if j ∈ S then x j else 1) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        rw [h1, h2, mul_one]
  rw [hprod]
  by_cases hx : ∀ j ∈ S, x j = 1
  · rw [ite_eq_left hx]; exact Finset.prod_eq_one hx
  · rw [ite_eq_right hx]
    push Not at hx
    rcases hx with ⟨j₀, hj₀, hxj₀⟩
    refine Finset.prod_eq_zero hj₀ ?_
    rcases zmod_two_eq_zero_or_one (x j₀) with h0 | h1
    · exact h0
    · exact False.elim (hxj₀ h1)

/-- Exact cardinality of `(coordOneFlat S : Set _) ∩ coordAffineSubspace T b`. -/
theorem ncard_coordOneFlat_inter_coordAffineSubspace {m : ℕ} (S T : Finset (Fin m))
    (b : Fin m → ZMod 2) :
    ((coordOneFlat S : Set (Fin m → ZMod 2)) ∩ coordAffineSubspace T b).ncard =
      if ∀ j ∈ S ∩ T, b j = 1 then 2 ^ (m - #(S ∪ T)) else 0 := by
  by_cases hcompat : ∀ j ∈ S ∩ T, b j = 1
  · rw [ite_eq_left hcompat]
    let b' : Fin m → ZMod 2 := fun j ↦ if j ∈ S then 1 else b j
    have hinter : (coordOneFlat S : Set (Fin m → ZMod 2)) ∩ coordAffineSubspace T b =
        (coordAffineSubspace (S ∪ T) b' : Set (Fin m → ZMod 2)) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_coordOneFlat_iff,
        mem_coordAffineSubspace_iff, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨hxS, hxT⟩ j (hjS | hjT)
        · simp [b', hjS, hxS j hjS]
        · by_cases hjS : j ∈ S <;> simp [b', hjS, hxS, hxT, hjT]
      · intro hx
        refine ⟨fun j hjS ↦ by simpa [b', hjS] using hx j (Or.inl hjS), fun j hjT ↦ ?_⟩
        have h := hx j (Or.inr hjT)
        by_cases hjS : j ∈ S
        · simp only [b', hjS, ↓reduceIte] at h
          rw [h, hcompat j (Finset.mem_inter.mpr ⟨hjS, hjT⟩)]
        · simpa [b', hjS] using h
    rw [hinter, ncard_affineSubspace_eq_pow_finrank_direction (coordAffineSubspace_nonempty _ _),
      finrank_direction_coordAffineSubspace]
  · rw [ite_eq_right hcompat]
    push Not at hcompat
    rcases hcompat with ⟨j₀, hj₀, hbj₀⟩
    rcases Finset.mem_inter.mp hj₀ with ⟨hj₀S, hj₀T⟩
    have hemp : (coordOneFlat S : Set (Fin m → ZMod 2)) ∩ coordAffineSubspace T b = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hxS, hxT⟩
      exact hbj₀ ((hxT j₀ hj₀T).symm.trans (hxS j₀ hj₀S))
    rw [hemp, Set.ncard_empty]

/-- Exact cardinality of `(coordOneFlat S : Set _) ∩ coordZeroFlat T`. -/
theorem ncard_coordOneFlat_inter_coordZeroFlat {m : ℕ} (S T : Finset (Fin m)) :
    ((coordOneFlat S : Set (Fin m → ZMod 2)) ∩ coordZeroFlat T).ncard =
      if Disjoint S T then 2 ^ (m - #(S ∪ T)) else 0 := by
  rw [coordZeroFlat_def, ncard_coordOneFlat_inter_coordAffineSubspace]
  have hiff : (∀ j ∈ S ∩ T, (0 : Fin m → ZMod 2) j = 1) ↔ Disjoint S T := by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact ⟨fun h j hj ↦ (by decide : (0 : ZMod 2) ≠ 1) (h j hj),
      fun h j hj ↦ False.elim (h j hj)⟩
  by_cases h : Disjoint S T
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Parity criterion for the intersection of `coordOneFlat S` and `coordAffineSubspace T b`. -/
theorem dotProduct_flatIndicator_coordOneFlat_coordAffineSubspace_eq_one_iff {m : ℕ}
    (S T : Finset (Fin m)) (b : Fin m → ZMod 2) :
    flatIndicator (ZMod 2) (coordOneFlat S : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (coordAffineSubspace T b : Set (Fin m → ZMod 2)) = 1 ↔
      (∀ j ∈ S ∩ T, b j = 1) ∧ S ∪ T = Finset.univ := by
  rw [dotProduct_flatIndicator, ncard_coordOneFlat_inter_coordAffineSubspace]
  by_cases hcompat : ∀ j ∈ S ∩ T, b j = 1
  · rw [ite_eq_left hcompat, iff_true_intro hcompat, true_and]
    by_cases huniv : S ∪ T = Finset.univ
    · simp [huniv]
    · have hlt : #(S ∪ T) < m := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr huniv)
      have hz : ((2 ^ (m - #(S ∪ T)) : ℕ) : ZMod 2) = 0 :=
        ZMod.natCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
      rw [hz, iff_false_intro huniv]
      decide
  · rw [ite_eq_right hcompat, Nat.cast_zero, iff_false_intro hcompat, false_and]
    decide

/-- Intersection of `coordOneFlat S` (`x j = 1` for `j ∈ S`) and `coordZeroFlat T`
(`x j = 0` for `j ∈ T`) has odd cardinality (dot product `1`) if and only if `S` and `T`
partition `Finset.univ`. -/
theorem dotProduct_flatIndicator_coordOneFlat_coordZeroFlat_eq_one_iff {m : ℕ}
    (S T : Finset (Fin m)) :
    flatIndicator (ZMod 2) (coordOneFlat S : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (coordZeroFlat T : Set (Fin m → ZMod 2)) = 1 ↔
      Disjoint S T ∧ S ∪ T = Finset.univ := by
  rw [coordZeroFlat_def, dotProduct_flatIndicator_coordOneFlat_coordAffineSubspace_eq_one_iff]
  have hiff : (∀ j ∈ S ∩ T, (0 : Fin m → ZMod 2) j = 1) ↔ Disjoint S T := by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact ⟨fun h j hj ↦ (by decide : (0 : ZMod 2) ≠ 1) (h j hj),
      fun h j hj ↦ False.elim (h j hj)⟩
  rw [hiff]

/-- Dot product of a binary monomial `monomialFun (ZMod 2) (fun j ↦ if j ∈ S then 1 else 0)` with
the coordinate-zero flat indicator `flatIndicator (ZMod 2) (coordZeroFlat T : Set _)` equals `1`
if `S` and `T` partition `Finset.univ`, and `0` otherwise. -/
theorem dotProduct_monomialFun_coordZeroFlat {m : ℕ} (S T : Finset (Fin m)) :
    monomialFun (ZMod 2) (fun j ↦ if j ∈ S then 1 else 0) ⬝ᵥ
        flatIndicator (ZMod 2) (coordZeroFlat T : Set (Fin m → ZMod 2)) =
      if Disjoint S T ∧ S ∪ T = Finset.univ then 1 else 0 := by
  rw [monomialFun_indicator_eq_flatIndicator_coordOneFlat]
  rcases zmod_two_eq_zero_or_one
      (flatIndicator (ZMod 2) (coordOneFlat S : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (coordZeroFlat T : Set (Fin m → ZMod 2))) with h0 | h1
  · rw [h0, ite_eq_right (fun h ↦ by
      rw [← dotProduct_flatIndicator_coordOneFlat_coordZeroFlat_eq_one_iff] at h
      exact (by decide : (0 : ZMod 2) ≠ 1) (h0 ▸ h))]
  · rw [h1, ite_eq_left
      ((dotProduct_flatIndicator_coordOneFlat_coordZeroFlat_eq_one_iff S T).mp h1)]

end SubspaceIntersectionParity

/-! ### 7. Concrete binary witnesses -/

section ConcreteWitnesses

/-- The first-order binary Reed–Muller code $\mathcal{R}_2(1, 3)$ has minimum Hamming distance
$4$. -/
theorem hammingMinDist_reedMullerCode_zmod_two_one_three :
    Set.hammingMinDist
        (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)) = 4 := by
  simpa using hammingMinDist_reedMullerCode_zmod_two (r := 1) (m := 3) (by omega)

/-- The first-order binary Reed–Muller code $\mathcal{R}_2(1, 3)$ is `Nontrivial`. -/
theorem nontrivial_reedMullerCode_zmod_two_one_three :
    Nontrivial (reedMullerCode (ZMod 2) 1 3) := by
  have hpos : 0 < Set.hammingMinDist
      (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)) := by
    rw [hammingMinDist_reedMullerCode_zmod_two_one_three]; omega
  exact Set.nontrivial_coe_sort.mpr (Set.hammingMinDist_pos_iff.mp hpos)

/-- The second-order binary Reed–Muller code $\mathcal{R}_2(2, 4)$ has minimum Hamming distance
$4$. -/
theorem hammingMinDist_reedMullerCode_zmod_two_two_four :
    Set.hammingMinDist
        (reedMullerCode (ZMod 2) 2 4 : Set ((Fin 4 → ZMod 2) → ZMod 2)) = 4 := by
  simpa using hammingMinDist_reedMullerCode_zmod_two (r := 2) (m := 4) (by omega)

/-- The second-order binary Reed–Muller code $\mathcal{R}_2(2, 4)$ is `Nontrivial`. -/
theorem nontrivial_reedMullerCode_zmod_two_two_four :
    Nontrivial (reedMullerCode (ZMod 2) 2 4) := by
  have hpos : 0 < Set.hammingMinDist
      (reedMullerCode (ZMod 2) 2 4 : Set ((Fin 4 → ZMod 2) → ZMod 2)) := by
    rw [hammingMinDist_reedMullerCode_zmod_two_two_four]; omega
  exact Set.nontrivial_coe_sort.mpr (Set.hammingMinDist_pos_iff.mp hpos)

/-- Positive minimum-weight flat witness: `flatIndicator (ZMod 2) (coordZeroFlat {0} : Set _)`
belongs to $\mathcal{R}_2(1, 3)$ and achieves minimum weight $4$. -/
theorem flatIndicator_coordZeroFlat_mem_reedMullerCode_one_three :
    flatIndicator (ZMod 2) (coordZeroFlat ({0} : Finset (Fin 3)) : Set (Fin 3 → ZMod 2)) ∈
        reedMullerCode (ZMod 2) 1 3 ∧
      hammingNorm
        (flatIndicator (ZMod 2) (coordZeroFlat ({0} : Finset (Fin 3)) : Set (Fin 3 → ZMod 2))) =
          4 := by
  have hL : (coordZeroFlat ({0} : Finset (Fin 3)) : Set (Fin 3 → ZMod 2)).Nonempty :=
    coordAffineSubspace_nonempty _ _
  have hdim : Module.finrank (ZMod 2) (coordZeroFlat ({0} : Finset (Fin 3))).direction = 3 - 1 :=
    by rw [finrank_direction_coordZeroFlat]; decide
  exact (mem_reedMullerCode_and_hammingNorm_eq_iff (r := 1) (m := 3) (by omega) _).mpr
    ⟨coordZeroFlat {0}, hL, hdim, rfl⟩

/-- Negative sharpness witness: the point indicator `flatIndicator (ZMod 2) ({0} : Set _)` has
Hamming weight $1 < 4$ and therefore does not belong to $\mathcal{R}_2(1, 3)$. -/
theorem flatIndicator_singleton_zero_notMem_reedMullerCode_one_three :
    flatIndicator (ZMod 2) ({0} : Set (Fin 3 → ZMod 2)) ∉ reedMullerCode (ZMod 2) 1 3 := by
  intro hmem
  have hne : flatIndicator (ZMod 2) ({0} : Set (Fin 3 → ZMod 2)) ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp at this
  have hge := le_hammingNorm_of_mem_reedMullerCode_zmod_two (r := 1) (m := 3) (by omega) hmem hne
  have hwt : hammingNorm (flatIndicator (ZMod 2) ({0} : Set (Fin 3 → ZMod 2))) = 1 := by
    rw [hammingNorm_flatIndicator, Set.ncard_singleton]
  omega

end ConcreteWitnesses

end TauCeti
