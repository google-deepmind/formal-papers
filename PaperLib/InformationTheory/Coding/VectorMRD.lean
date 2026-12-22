/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.GabidulinDual
public import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# Vector Maximum Rank Distance Codes and Euclidean Duality

This module defines vector Maximum Rank Distance (MRD) codes over a field extension $E / F$ as
nonzero $E$-linear codes attaining the vector rank-metric Singleton bound
$\dim_E C + d_{\min, F}(C) = |\iota| + 1$, proves that every vector MRD code is Maximum Distance
Separable (MDS), and establishes that the Euclidean dual $C^\perp$ of any vector MRD code
$C \le E^\iota$ is again a vector MRD code of minimum rank distance $\dim_E C + 1$.

## Main definitions

* `RankMetric.IsVectorMRD`: predicate stating that a nonzero $E$-linear code $C \le E^\iota$
  attains the vector rank-metric Singleton bound
  `Module.finrank E C + rankMinDist F E C = Fintype.card ι + 1`.

## Main results

* `RankMetric.isVectorMRD_iff`, `RankMetric.IsVectorMRD.ne_bot`,
  `RankMetric.IsVectorMRD.finrank_add_rankMinDist_eq`, `RankMetric.IsVectorMRD.rankMinDist_eq`,
  `RankMetric.IsVectorMRD.le_rankWeight_of_ne_zero`: characterization and basic API for vector
  MRD codes.
* `RankMetric.IsGabidulinCode.isVectorMRD`: every Gabidulin code is a vector MRD code.
* `RankMetric.rankMinDist_le_hammingMinDist`, `RankMetric.IsVectorMRD.isMDS`: the rank minimum
  distance never exceeds the Hamming minimum distance, so every vector MRD code is MDS
  (`TauCeti.IsMDS C`).
* `RankMetric.IsVectorMRD.le_rankWeight_of_mem_euclideanDual`: every nonzero codeword in the
  Euclidean dual $C^\perp$ of a vector MRD code has rank weight at least $\dim_E C + 1$.
* `RankMetric.IsVectorMRD.rankMinDist_euclideanDual_eq`: when $\dim_E C < |\iota|$, the Euclidean
  dual $C^\perp$ has minimum rank distance $\dim_E C + 1$.
* `RankMetric.IsVectorMRD.euclideanDual`: the Euclidean dual of any vector MRD code of dimension
  strictly less than $|\iota|$ is again a vector MRD code.
* `RankMetric.exists_isVectorMRD_and_euclideanDual_zmod_two`: existence of a $[3, 1]$ vector MRD
  code and its $[3, 2]$ Euclidean dual over $\mathbb{F}_8 / \mathbb{F}_2$.

## References

* P. Delsarte, *Bilinear forms over a finite field, with applications to coding theory*,
  J. Combin. Theory Ser. A **25** (1978), 226–241, doi:10.1016/0097-3165(78)90015-8.
* E. M. Gabidulin, *Theory of codes with maximum rank distance*, Problems Inform. Transmission
  **21** (1985), 1–12, Zbl 0585.94013.
* U. Martínez-Peñas, *Theory of supports for linear codes endowed with the sum-rank metric*,
  Des. Codes Cryptogr. **87** (2019), 2295–2320, doi:10.1007/s10623-019-00619-8.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
* S. Lin and D. J. Costello, *Error Control Coding*, 2nd ed., Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7.
* Manasa Suresh B P, Vinayak Ramkumar, Myna Vajha, *Constructions of Secure Convertible Codes*,
  arXiv:2610.34863 (2026) (source licensed under CC BY 4.0).

## Tags

coding theory, rank metric, vector MRD code, MDS code, Euclidean dual
-/

public section

open scoped Matrix

namespace RankMetric

/-! ### 1. Vector MRD Codes and Basic API -/

section Basic

variable (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]

/-- An `E`-linear code `C ≤ E^ι` is a **vector Maximum Rank Distance (MRD) code** over `E / F` if
it is nonzero and attains the vector rank-metric Singleton bound
`dim_E C + rankMinDist F E C = |ι| + 1`. -/
@[expose] def IsVectorMRD (C : TauCeti.LinearCode E ι) : Prop :=
  C ≠ ⊥ ∧ Module.finrank E C + rankMinDist F E C = Fintype.card ι + 1

/-- Definitional unfolding of `IsVectorMRD`. -/
theorem isVectorMRD_def (C : TauCeti.LinearCode E ι) :
    IsVectorMRD F C = (C ≠ ⊥ ∧ Module.finrank E C + rankMinDist F E C = Fintype.card ι + 1) := by
  rfl

/-- Characterization of `IsVectorMRD`. -/
@[simp]
theorem isVectorMRD_iff {C : TauCeti.LinearCode E ι} :
    IsVectorMRD F C ↔ C ≠ ⊥ ∧ Module.finrank E C + rankMinDist F E C = Fintype.card ι + 1 := by
  rfl

/-- A vector MRD code is nonzero. -/
theorem IsVectorMRD.ne_bot {C : TauCeti.LinearCode E ι} (hC : IsVectorMRD F C) : C ≠ ⊥ :=
  hC.1

/-- A vector MRD code attains the vector rank-metric Singleton bound with equality. -/
theorem IsVectorMRD.finrank_add_rankMinDist_eq {C : TauCeti.LinearCode E ι}
    (hC : IsVectorMRD F C) :
    Module.finrank E C + rankMinDist F E C = Fintype.card ι + 1 :=
  hC.2

/-- Minimum rank distance formula for a vector MRD code. -/
theorem IsVectorMRD.rankMinDist_eq {C : TauCeti.LinearCode E ι} (hC : IsVectorMRD F C) :
    rankMinDist F E C = Fintype.card ι - Module.finrank E C + 1 := by
  have hle : Module.finrank E C ≤ Fintype.card ι :=
    (Submodule.finrank_le C).trans_eq (Module.finrank_fintype_fun_eq_card E)
  have hEq := hC.2
  omega

/-- Every nonzero codeword of a vector MRD code has rank weight at least `|ι| - dim_E C + 1`. -/
theorem IsVectorMRD.le_rankWeight_of_ne_zero {C : TauCeti.LinearCode E ι} (hC : IsVectorMRD F C)
    {c : ι → E} (hc : c ∈ C) (hcne : c ≠ 0) :
    Fintype.card ι - Module.finrank E C + 1 ≤ rankWeight F E c := by
  rw [← hC.rankMinDist_eq F]
  exact rankMinDist_le_rankWeight F E hc hcne

/-- Every Gabidulin code is a vector MRD code. -/
theorem IsGabidulinCode.isVectorMRD [Fintype F] {k : ℕ} {C : TauCeti.LinearCode E ι}
    (hC : IsGabidulinCode F k C) : IsVectorMRD F C := by
  have hdim := hC.finrank_eq F
  have hdist := hC.rankMinDist_eq F
  rcases (isGabidulinCode_iff F).mp hC with ⟨hk1, hkn, -, -, -⟩
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  exact ⟨hne, by omega⟩

end Basic

/-! ### 2. Every Vector MRD Code Is MDS -/

section VectorMRDIsMDS

variable (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]

/-- The rank minimum distance of any linear code over `E / F` never exceeds its Hamming minimum
distance. -/
theorem rankMinDist_le_hammingMinDist [DecidableEq E] {C : TauCeti.LinearCode E ι} (hC : C ≠ ⊥) :
    rankMinDist F E C ≤ (C : Set (ι → E)).hammingMinDist := by
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hcne, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC'
  have hcC : c ∈ C := hc
  calc rankMinDist F E C
      ≤ rankWeight F E c := rankMinDist_le_rankWeight F E hcC hcne
    _ ≤ (Function.support c).ncard := rankWeight_le_card_support F c
    _ = hammingNorm c := (TauCeti.hammingNorm_eq_ncard_support c).symm
    _ = (C : Set (ι → E)).hammingMinDist := hwt

/-- Every vector MRD code over `E / F` is a Maximum Distance Separable (MDS) code. -/
theorem IsVectorMRD.isMDS [DecidableEq E] {C : TauCeti.LinearCode E ι} (hC : IsVectorMRD F C) :
    TauCeti.IsMDS C := by
  rw [TauCeti.isMDS_iff_forall_ncard_support_gt hC.ne_bot]
  intro x hx hxne
  have hwt_ge := hC.le_rankWeight_of_ne_zero F hx hxne
  have hwt_le := rankWeight_le_card_support F x
  omega

end VectorMRDIsMDS

/-! ### 3. Euclidean Duality of Vector MRD Codes -/

section Duality

variable (F : Type*) {E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]

private lemma ncard_fin_ge {k n : ℕ} (hkn : k ≤ n) :
    ({j : Fin n | k ≤ (j : ℕ)} : Set (Fin n)).ncard = n - k := by
  let s : Set (Fin n) := Set.range (Fin.castLE hkn : Fin k → Fin n)
  have hs_eq : ({j : Fin n | k ≤ (j : ℕ)} : Set (Fin n)) = sᶜ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_range, not_exists, s]
    constructor
    · intro hj t htj
      have htj_val : (t : ℕ) = (j : ℕ) := congrArg Fin.val htj
      omega
    · intro h
      by_contra hlt
      exact h ⟨j, Nat.lt_of_not_le hlt⟩ (Fin.ext rfl)
  have hs_card : s.ncard = k :=
    (Set.ncard_range_of_injective (Fin.castLE_injective hkn)).trans (Nat.card_fin k)
  rw [hs_eq, Set.ncard_compl s, Nat.card_eq_fintype_card, Fintype.card_fin, hs_card]

private lemma le_rankWeight_of_mem_euclideanDual_fin {n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} (hC : IsVectorMRD F C)
    {y : Fin n → E} (hy : y ∈ C.euclideanDual) (hyne : y ≠ 0) :
    Module.finrank E C + 1 ≤ rankWeight F E y := by
  classical
  set k := Module.finrank E C
  set r := rankWeight F E y
  by_contra hlt
  have hrk : r ≤ k := by omega
  have hkn : k ≤ n :=
    (Submodule.finrank_le C).trans_eq
      ((Module.finrank_fintype_fun_eq_card E).trans (Fintype.card_fin n))
  -- Step 1: Put `y` into `GL_n(F)` zero-padded normal form `y = padRightZero n y' ᵥ* Q_E`.
  obtain ⟨y', Q, hQ, -, hy_eq⟩ := exists_padRightZero_mul_unit_of_rankWeight_eq F y
  have hQT_unit : IsUnit Qᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hQ
  let QT_inv_F : Matrix (Fin n) (Fin n) F := ↑hQT_unit.unit⁻¹
  let QT_E : Matrix (Fin n) (Fin n) E := Qᵀ.map (algebraMap F E)
  let QT_inv_E : Matrix (Fin n) (Fin n) E := QT_inv_F.map (algebraMap F E)
  let Q_E : Matrix (Fin n) (Fin n) E := Q.map (algebraMap F E)
  have hmul_r : QT_E * QT_inv_E = 1 := by
    have hmul_inv : Qᵀ * QT_inv_F = 1 := hQT_unit.unit.mul_inv
    rw [← Matrix.map_mul, hmul_inv]
    exact Matrix.map_one (algebraMap F E) (map_zero _) (map_one _)
  have hmul_l : QT_inv_E * QT_E = 1 := by
    have hinv_mul : QT_inv_F * Qᵀ = 1 := hQT_unit.unit.inv_mul
    rw [← Matrix.map_mul, hinv_mul]
    exact Matrix.map_one (algebraMap F E) (map_zero _) (map_one _)
  -- Step 2: Transport `C` by the rank-preserving automorphism `φE := (· ᵥ* QT_E)`.
  let φE : (Fin n → E) ≃ₗ[E] (Fin n → E) :=
    LinearEquiv.ofLinearMap (Matrix.vecMulLinear QT_E) (Matrix.vecMulLinear QT_inv_E)
      (LinearMap.ext fun v ↦ by
        change (v ᵥ* QT_inv_E) ᵥ* QT_E = v
        rw [Matrix.vecMul_vecMul, hmul_l, Matrix.vecMul_one])
      (LinearMap.ext fun v ↦ by
        change (v ᵥ* QT_E) ᵥ* QT_inv_E = v
        rw [Matrix.vecMul_vecMul, hmul_r, Matrix.vecMul_one])
  let C' : TauCeti.LinearCode E (Fin n) := C.map φE.toLinearMap
  have hdimC' : Module.finrank E C' = k := by
    simpa [C', k] using LinearEquiv.finrank_map_eq φE C
  -- Step 3: Show the projection `π : C' →ₗ[E] (Fin k → E)` onto the first `k` coordinates is
  -- bijective using the MRD lower bound on `C`.
  let π : C' →ₗ[E] (Fin k → E) :=
    { toFun := fun c i ↦ c.val (Fin.castLE hkn i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro c' hc'
    by_contra hc'_ne
    have h1_ne : c'.val ≠ 0 := fun h ↦ hc'_ne (Subtype.ext h)
    rcases c'.property with ⟨c, hc, hce⟩
    have hc_ne : c ≠ 0 := by
      intro h0
      apply h1_ne
      rw [← hce, h0, map_zero]
    have hwt_eq : rankWeight F E c'.val = rankWeight F E c := by
      rw [← hce]
      exact rankWeight_vecMul_map_of_isUnit F c hQT_unit
    have hwt_ge : n - k + 1 ≤ rankWeight F E c'.val := by
      rw [hwt_eq]
      simpa [k, Fintype.card_fin] using hC.le_rankWeight_of_ne_zero F hc hc_ne
    have hsupp : Function.support c'.val ⊆ {j : Fin n | k ≤ (j : ℕ)} := by
      intro j hj
      by_contra hltj
      have hjk : (j : ℕ) < k := Nat.lt_of_not_le hltj
      exact hj (congrFun hc' ⟨j, hjk⟩)
    have hcard_le : (Function.support c'.val).ncard ≤ n - k :=
      (Set.ncard_le_ncard hsupp (Set.toFinite _)).trans_eq (ncard_fin_ge hkn)
    have hwt_le : rankWeight F E c'.val ≤ n - k :=
      (rankWeight_le_card_support F c'.val).trans hcard_le
    omega
  have hπ_bij : Function.Bijective π :=
    ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hdimC'])).mp hπ_inj⟩
  -- Step 4: Lift a basis vector `e_{i₀}` with `y' i₀ ≠ 0` to `c' ∈ C'` and contradict `c ⬝ᵥ y = 0`.
  have hy'_ne : y' ≠ 0 := by
    intro h0
    apply hyne
    rw [hy_eq, h0, padRightZero_zero, Matrix.zero_vecMul]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, y' i₀ ≠ 0 := Function.ne_iff.mp hy'_ne
  let target : Fin k → E := Pi.single (Fin.castLE hrk i₀) 1
  obtain ⟨⟨c', hc'⟩, hπc'⟩ := hπ_bij.2 target
  rcases hc' with ⟨c, hc, rfl⟩
  have hφc : φE.toLinearMap c = c ᵥ* QT_E := rfl
  have horth : (c ᵥ* QT_E) ⬝ᵥ padRightZero n y' = 0 := by
    have hQT_eq : QT_E = Q_Eᵀ := Matrix.transpose_map
    have hdot_mulVec :
        (c ᵥ* Q_Eᵀ) ⬝ᵥ padRightZero n y' = c ⬝ᵥ (Q_Eᵀ *ᵥ padRightZero n y') :=
      (Matrix.dotProduct_mulVec c Q_Eᵀ (padRightZero n y')).symm
    have hmulVec_transpose : Q_Eᵀ *ᵥ padRightZero n y' = padRightZero n y' ᵥ* Q_E :=
      Matrix.mulVec_transpose Q_E (padRightZero n y')
    rw [hQT_eq, hdot_mulVec, hmulVec_transpose, ← hy_eq]
    exact (Submodule.mem_euclideanDual.mp hy) c hc
  have hcalc : (c ᵥ* QT_E) ⬝ᵥ padRightZero n y' = y' i₀ := by
    have hrn : r ≤ n := hrk.trans hkn
    rw [dotProduct_padRightZero hrn]
    have hterm : ∀ s : Fin r,
        (c ᵥ* QT_E) (Fin.castLE hrn s) * y' s =
          (if s = i₀ then y' i₀ else 0) := by
      intro s
      have hs_eq : Fin.castLE hrn s = Fin.castLE hkn (Fin.castLE hrk s) := rfl
      have hval : (c ᵥ* QT_E) (Fin.castLE hrn s) = target (Fin.castLE hrk s) := by
        rw [hs_eq, ← hφc]
        exact congrFun hπc' (Fin.castLE hrk s)
      rw [hval]
      by_cases hsi : s = i₀
      · subst hsi
        simp [target]
      · have hne : Fin.castLE hrk s ≠ Fin.castLE hrk i₀ :=
          fun h ↦ hsi (Fin.castLE_injective hrk h)
        simp [target, hsi, hne]
    calc ∑ s : Fin r, (c ᵥ* QT_E) (Fin.castLE hrn s) * y' s
        = ∑ s : Fin r, if s = i₀ then y' i₀ else 0 := Finset.sum_congr rfl fun s _ ↦ hterm s
      _ = y' i₀ := by simp
  exact hi₀ (hcalc.symm.trans horth)

/-- Every nonzero codeword in the Euclidean dual of a vector MRD code `C ≤ E^ι` has rank weight
at least `dim_E C + 1`. -/
theorem IsVectorMRD.le_rankWeight_of_mem_euclideanDual {C : TauCeti.LinearCode E ι}
    (hC : IsVectorMRD F C) {y : ι → E} (hy : y ∈ C.euclideanDual) (hyne : y ≠ 0) :
    Module.finrank E C + 1 ≤ rankWeight F E y := by
  -- Step 1: Transport `C` along an equivalence `e : Fin |ι| ≃ ι`.
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eL : (ι → E) ≃ₗ[E] (Fin (Fintype.card ι) → E) := LinearEquiv.funCongrLeft E E e
  let C₀ : TauCeti.LinearCode E (Fin (Fintype.card ι)) := C.map eL.toLinearMap
  have hdim₀ : Module.finrank E C₀ = Module.finrank E C := LinearEquiv.finrank_map_eq eL C
  have hne₀ : C₀ ≠ ⊥ := by
    intro hbot
    apply hC.ne_bot
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : eL x = 0 := by
      have hmem : eL x ∈ C₀ := ⟨x, hx, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hmem
    exact eL.injective (hx0.trans (map_zero eL).symm)
  -- Step 2: Verify `C₀` is vector MRD and `eL y ∈ C₀.euclideanDual`.
  have hdist₀ : rankMinDist F E C₀ = rankMinDist F E C := by
    apply le_antisymm
    · obtain ⟨c₀, hc₀, hc₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC.ne_bot
      have hle_all : ∀ c ∈ C, c ≠ 0 → rankMinDist F E C₀ ≤ rankWeight F E c := by
        intro c hc hcne
        have hec_ne : eL.toLinearMap c ≠ 0 :=
          fun h ↦ hcne (eL.injective (h.trans (map_zero eL).symm))
        have hle_c0 := rankMinDist_le_rankWeight F E (C := C₀) ⟨c, hc, rfl⟩ hec_ne
        have hwt_eq : rankWeight F E (eL.toLinearMap c) = rankWeight F E c :=
          rankWeight_comp_equiv F c e
        omega
      exact le_rankMinDist F E ⟨c₀, hc₀, hc₀ne⟩ hle_all
    · obtain ⟨c₀, hc₀, hc₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₀
      refine le_rankMinDist F E ⟨c₀, hc₀, hc₀ne⟩ ?_
      rintro _ ⟨c, hc, rfl⟩ hec_ne
      have hcne : c ≠ 0 := fun h ↦ hec_ne (by simp [h])
      have hwt_eq : rankWeight F E (eL.toLinearMap c) = rankWeight F E c :=
        rankWeight_comp_equiv F c e
      rw [hwt_eq]
      exact rankMinDist_le_rankWeight F E hc hcne
  have hC₀ : IsVectorMRD F C₀ := by
    refine ⟨hne₀, ?_⟩
    rw [hdim₀, hdist₀, Fintype.card_fin]
    exact hC.finrank_add_rankMinDist_eq F
  have hy₀ : eL y ∈ C₀.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    rintro _ ⟨x, hx, rfl⟩
    have hsum : (eL.toLinearMap x) ⬝ᵥ (eL y) = x ⬝ᵥ y := by
      simp only [dotProduct, eL, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
      exact e.sum_comp fun i ↦ x i * y i
    rw [hsum]
    exact Submodule.mem_euclideanDual.mp hy x hx
  -- Step 3: Apply the `Fin n` result and pull the rank weight back along `e`.
  have hy₀ne : eL y ≠ 0 := fun h ↦ hyne (eL.injective (h.trans (map_zero eL).symm))
  have hres := le_rankWeight_of_mem_euclideanDual_fin F hC₀ hy₀ hy₀ne
  rw [hdim₀, show eL y = y ∘ e from rfl, rankWeight_comp_equiv] at hres
  exact hres

private lemma euclideanDual_ne_bot
    {C : TauCeti.LinearCode E ι} (hdim : Module.finrank E C < Fintype.card ι) :
    C.euclideanDual ≠ ⊥ := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  intro hbot
  rw [hbot, finrank_bot] at hsum
  omega

/-- When `dim_E C < |ι|`, the Euclidean dual of a vector MRD code `C ≤ E^ι` has minimum rank
distance `dim_E C + 1`. -/
theorem IsVectorMRD.rankMinDist_euclideanDual_eq {C : TauCeti.LinearCode E ι}
    (hC : IsVectorMRD F C) (hdim : Module.finrank E C < Fintype.card ι) :
    rankMinDist F E C.euclideanDual = Module.finrank E C + 1 := by
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_ne := euclideanDual_ne_bot hdim
  have hle := finrank_add_rankMinDist_le F hdual_ne
  obtain ⟨y₀, hy₀, hy₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
  have hge : Module.finrank E C + 1 ≤ rankMinDist F E C.euclideanDual :=
    le_rankMinDist F E ⟨y₀, hy₀, hy₀ne⟩ fun y hy hyne ↦
      hC.le_rankWeight_of_mem_euclideanDual F hy hyne
  omega

/-- **Euclidean duality of vector MRD codes**: the Euclidean dual of any vector MRD code
`C ≤ E^ι` with `dim_E C < |ι|` is again a vector MRD code. -/
theorem IsVectorMRD.euclideanDual {C : TauCeti.LinearCode E ι}
    (hC : IsVectorMRD F C) (hdim : Module.finrank E C < Fintype.card ι) :
    IsVectorMRD F C.euclideanDual := by
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_ne := euclideanDual_ne_bot hdim
  have hdual_dist := hC.rankMinDist_euclideanDual_eq F hdim
  exact ⟨hdual_ne, by omega⟩

end Duality

/-! ### 4. Concrete Example -/

section Example

/-- Existence of a `[3, 1]` vector MRD code over a cubic extension `E / ZMod 2` that is MDS and
whose Euclidean dual is a `[3, 2]` vector MRD code of minimum rank distance `2`. -/
theorem exists_isVectorMRD_and_euclideanDual_zmod_two :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra (ZMod 2) E)
      (C : TauCeti.LinearCode E (Fin 3)),
      Module.finrank (ZMod 2) E = 3 ∧
      Module.finrank E C = 1 ∧
      IsVectorMRD (ZMod 2) C ∧
      TauCeti.IsMDS C ∧
      IsVectorMRD (ZMod 2) C.euclideanDual ∧
      rankMinDist (ZMod 2) E C.euclideanDual = 2 := by
  classical
  obtain ⟨E, hField, hFin, hAlg, _, _, C, hfin, _, _, hGab, _, _, _, _, _, _⟩ :=
    exists_gabidulinCode_euclideanDual_witness_zmod_two
  let _ : Field E := hField
  let _ : Fintype E := hFin
  let _ : DecidableEq E := Classical.decEq E
  let _ : Algebra (ZMod 2) E := hAlg
  have hMRD : IsVectorMRD (ZMod 2) C := hGab.isVectorMRD (ZMod 2)
  have hdim : Module.finrank E C = 1 := hGab.finrank_eq (ZMod 2)
  have hlt : Module.finrank E C < Fintype.card (Fin 3) := by simp [hdim]
  refine ⟨E, hField, hFin, inferInstance, hAlg, C, hfin, hdim, hMRD, hMRD.isMDS (ZMod 2),
    hMRD.euclideanDual (ZMod 2) hlt, ?_⟩
  rw [hMRD.rankMinDist_euclideanDual_eq (ZMod 2) hlt, hdim]

end Example

end RankMetric
