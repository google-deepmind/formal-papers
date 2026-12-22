module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

import PaperLib.Analysis.BanachLocalTheory.Khintchine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Relative-Doubling Regularization, Croot--Sisask Almost-Periodicity, and Chang Covering

This module develops Sanders's multi-scale relative-doubling regularization pipeline in finite
exponent-$2$ abelian groups:

1. **Sumset monotonicity and telescoping pigeonhole**: `Finset.nsmul_mono_of_zero_mem` and
   `Finset.exists_lt_card_add_nsmul_le_rpow` extract an intermediate scale `s < m` whose
   one-step expansion ratio is bounded by the `m`-th root of the `m`-step expansion ratio.
2. **Chang's covering lemma in exponent-$2$ groups**:
   `Finset.exists_addSubgroup_of_card_nsmul_lt_two_pow` converts `#((3 * k + 1) • X) < 2 ^ k * #X`
   (with `0 ∈ X`) into a finite additive subgroup `U` containing `X` at density `> 2 ^ (-k)`.
3. **Croot--Sisask `L^{2p}` almost-periodicity**:
   `Finset.exists_crootSisask_almostPeriod_of_card_add_le` combines Rademacher symmetrization,
   scalar even-moment Khintchine (`TauCeti.expect_abs_sum_units_smul_pow_two_mul_le`), Markov
   selection, and fiber pigeonholing to construct a dense set of almost-periods `X` satisfying
   `m • X ⊆ 4 • S`.
4. **Multi-scale relative-doubling regularization and Chang subgroup extraction**:
   `Finset.exists_relative_doubling_regularization_of_card_add_le` iterates Croot--Sisask and
   telescoping pigeonhole across `t ≥ 1` scales (`r = 5 ^ t`) to reduce the relative doubling
   constant from `K` to `e`, yielding `Finset.exists_addSubgroup_chang_covering_of_card_add_le`
   together with the canonical depth/radius/loss parameters `Finset.regularizationDepth`,
   `Finset.regularizationRadius`, `Finset.regularizationLossExp`, and their sub-polynomial bounds.

## Main declarations

- `Finset.nsmul_mono_of_zero_mem`, `Finset.exists_lt_card_add_nsmul_le_rpow`
- `Finset.exists_addSubgroup_of_card_nsmul_lt_two_pow`
- `Finset.exists_crootSisask_almostPeriod_of_card_add_le`
- `Finset.exists_relative_doubling_regularization_of_card_add_le`
- `Finset.changSubgroupLossConst`, `Finset.regularizationDepth`, `Finset.regularizationRadius`,
  `Finset.regularizationLossExp`
- `Finset.exists_regularizationLossExp_le_mul_log_rpow`,
  `Finset.exists_regularizationRadius_le_mul_log_rpow`
- `Finset.exists_addSubgroup_chang_covering_of_card_add_le`,
  `Finset.exists_chang_covering_witness_zmod2`
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Finset

/-! ### Section 1: Sumset monotonicity and telescoping pigeonhole -/

section SumsetTelescoping

/-- If `0 ∈ A` in an additive commutative monoid, iterated sumsets `n • A` are monotone in `n`. -/
theorem nsmul_mono_of_zero_mem {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∈ A) {m n : ℕ} (hmn : m ≤ n) :
    m • A ⊆ n • A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_nsmul]
  exact fun x hx ↦ by simpa using add_mem_add hx (zero_mem_nsmul h0)

/-- Telescoping pigeonhole for iterated sumsets: if `A` and `X` are nonempty finite subsets of a
cancellative additive commutative monoid and `|A + m • X| ≤ C |A|` with `m ≥ 1`, then some
intermediate translate `A + s • X` (`s < m`) expands by at most `C ^ (1 / m)` upon adding `X`. -/
theorem exists_lt_card_add_nsmul_le_rpow {G : Type*} [AddCommMonoid G] [IsCancelAdd G]
    [DecidableEq G] {A X : Finset G} (hA : A.Nonempty) (hX : X.Nonempty) {m : ℕ} (hm : 1 ≤ m)
    {C : ℝ} (hC : (#(A + m • X) : ℝ) ≤ C * (#A : ℝ)) :
    ∃ s < m, (#((A + s • X) + X) : ℝ) ≤ C ^ (1 / (m : ℝ)) * (#(A + s • X) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA_le : (#A : ℝ) ≤ (#(A + m • X) : ℝ) := by
    obtain ⟨x, hx⟩ := hX.nsmul (n := m)
    exact_mod_cast (card_image_of_injective A (add_left_injective x)).symm.trans_le
      (card_le_card fun z hz ↦ by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hz; exact add_mem_add ha hx)
  have hC_pos : 0 < C := by nlinarith
  by_contra h
  push Not at h
  have hr_pos : 0 < C ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hC_pos _
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (C ^ (1 / (m : ℝ))) ^ k * (#A : ℝ) < (#(A + k • X) : ℝ) := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hj
      · simpa using h 0 hm
      · have hj_lt := ih (Nat.pos_of_ne_zero hj) (Nat.le_of_succ_le hkm)
        calc (C ^ (1 / (m : ℝ))) ^ (j + 1) * (#A : ℝ)
            = C ^ (1 / (m : ℝ)) * ((C ^ (1 / (m : ℝ))) ^ j * (#A : ℝ)) := by rw [pow_succ']; ring
          _ < C ^ (1 / (m : ℝ)) * (#(A + j • X) : ℝ) := mul_lt_mul_of_pos_left hj_lt hr_pos
          _ < (#((A + j • X) + X) : ℝ) := h j hkm
          _ = (#(A + (j + 1) • X) : ℝ) := by rw [add_assoc, ← succ_nsmul]
  have hpow : (C ^ (1 / (m : ℝ))) ^ m = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le, one_div_mul_cancel hm_pos.ne',
      Real.rpow_one]
  have hlt := hstep m hm le_rfl
  rw [hpow] at hlt
  linarith

end SumsetTelescoping

/-! ### Section 2: Chang's covering lemma in exponent-2 groups -/

section ChangCovering

private lemma add_self_eq_zero_of_two_nsmul {G : Type*} [AddCommGroup G]
    (hG : ∀ y : G, 2 • y = 0) (y : G) : y + y = 0 := by
  simpa [two_nsmul] using hG y

private lemma neg_eq_self_of_two_nsmul {G : Type*} [AddCommGroup G]
    (hG : ∀ y : G, 2 • y = 0) (y : G) : -y = y :=
  neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_of_two_nsmul hG y)

private lemma sum_add_sum_eq_sum_symmDiff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (hG : ∀ y : G, 2 • y = 0) (I J : Finset G) :
    (∑ x ∈ I, x) + (∑ x ∈ J, x) = ∑ x ∈ symmDiff I J, x := by
  have hdisj : Disjoint (symmDiff I J) (I ∩ J) := disjoint_left.mpr fun x h1 h2 ↦ by
    rw [mem_symmDiff] at h1; rw [mem_inter] at h2; tauto
  have hunion : symmDiff I J ∪ (I ∩ J) = I ∪ J := by
    ext x; simp only [mem_union, mem_symmDiff, mem_inter]; tauto
  rw [← sum_union_inter (f := fun x ↦ x), ← hunion, sum_union hdisj, add_assoc,
    add_self_eq_zero_of_two_nsmul hG, add_zero]

private def expTwoSpan {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) : Finset G :=
  T.powerset.image (fun I ↦ ∑ x ∈ I, x)

private lemma expTwoSpan_add_self {G : Type*} [AddCommGroup G] [DecidableEq G]
    (hG : ∀ y : G, 2 • y = 0) (T : Finset G) :
    expTwoSpan T + expTwoSpan T = expTwoSpan T := by
  ext z
  simp only [mem_add, expTwoSpan, mem_image, mem_powerset]
  constructor
  · rintro ⟨_, ⟨I, hI, rfl⟩, _, ⟨J, hJ, rfl⟩, rfl⟩
    refine ⟨symmDiff I J, fun x hx ↦ ?_, (sum_add_sum_eq_sum_symmDiff hG I J).symm⟩
    rw [mem_symmDiff] at hx; rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hI h; exact hJ h]
  · rintro ⟨I, hI, rfl⟩
    exact ⟨∑ x ∈ I, x, ⟨I, hI, rfl⟩, 0, ⟨∅, empty_subset T, sum_empty⟩, add_zero _⟩

private lemma expTwoSpan_subset_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X T : Finset G} (h0X : (0 : G) ∈ X) (hT : T ⊆ 3 • X) :
    expTwoSpan T ⊆ (3 * #T) • X := by
  have hsum : ∀ {S I : Finset G}, I ⊆ S → (∑ x ∈ I, x) ∈ (#I) • S := by
    intro S I hIS
    induction I using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha, succ_nsmul']
      exact add_mem_add (hIS (mem_insert_self a J)) (ih ((subset_insert a J).trans hIS))
  intro z hz
  obtain ⟨I, hI, rfl⟩ := mem_image.mp hz
  have hmem : (∑ x ∈ I, x) ∈ (#I) • (3 • X) := hsum ((mem_powerset.mp hI).trans hT)
  rw [← mul_nsmul', mul_comm] at hmem
  exact nsmul_mono_of_zero_mem h0X (Nat.mul_le_mul_left 3 (card_le_card (mem_powerset.mp hI))) hmem

/-- **Chang's covering lemma in exponent-$2$ abelian groups**: if `0 ∈ X` and
`#((3 * k + 1) • X) < 2 ^ k * #X`, then there exists a finite additive subgroup `U` of `G` with
carrier `U_fin` such that `X ⊆ U_fin ⊆ (3 * k + 1) • X` and `2 ^ (-k) * #U_fin < #X`. -/
theorem exists_addSubgroup_of_card_nsmul_lt_two_pow
    {G : Type*} [AddCommGroup G] [DecidableEq G] (hG : ∀ y : G, 2 • y = 0)
    {X : Finset G} (h0X : (0 : G) ∈ X) {k : ℕ}
    (hcard : (#((3 * k + 1) • X) : ℝ) < (2 : ℝ) ^ (k : ℝ) * (#X : ℝ)) :
    ∃ (U : AddSubgroup G) (U_fin : Finset G),
      (U : Set G) = (U_fin : Set G) ∧
      X ⊆ U_fin ∧
      U_fin ⊆ (3 * k + 1) • X ∧
      (2 : ℝ) ^ (-(k : ℝ)) * (#U_fin : ℝ) < (#X : ℝ) := by
  classical
  let IsIndep (T : Finset G) : Prop :=
    ∀ I ∈ T.powerset, ∀ J ∈ T.powerset, ∀ x ∈ X, ∀ y ∈ X,
      (∑ t ∈ I, t) + x = (∑ t ∈ J, t) + y → I = J ∧ x = y
  let ℱ : Finset (Finset G) := (3 • X).powerset.filter IsIndep
  have h0_mem : (∅ : Finset G) ∈ ℱ :=
    mem_filter.mpr ⟨empty_mem_powerset _, fun I hI J hJ x _ y _ h ↦ by
      rw [mem_powerset, subset_empty] at hI hJ; subst hI; subst hJ
      simpa using h⟩
  obtain ⟨T, hT_mem, hT_max⟩ := exists_max_image ℱ (fun T ↦ #T) ⟨∅, h0_mem⟩
  have hT_sub : T ⊆ 3 • X := mem_powerset.mp (mem_filter.mp hT_mem).1
  have hT_indep : IsIndep T := (mem_filter.mp hT_mem).2
  have hT_card_lt : #T < k := by
    by_contra hk_le
    push Not at hk_le
    obtain ⟨T', hT'_sub, hT'_card⟩ := exists_subset_card_eq hk_le
    let f : Finset G × G → G := fun p ↦ (∑ t ∈ p.1, t) + p.2
    have hfinj : Set.InjOn f ((T'.powerset ×ˢ X : Finset (Finset G × G)) : Set _) := by
      intro p hp q hq heq
      rw [mem_coe, mem_product] at hp hq
      have h1 := hT_indep p.1 (mem_powerset.mpr ((mem_powerset.mp hp.1).trans hT'_sub))
        q.1 (mem_powerset.mpr ((mem_powerset.mp hq.1).trans hT'_sub)) p.2 hp.2 q.2 hq.2 heq
      exact Prod.ext h1.1 h1.2
    have himg_sub : (T'.powerset ×ˢ X).image f ⊆ (3 * k + 1) • X := by
      intro z hz
      obtain ⟨⟨I, x⟩, hIx, rfl⟩ := mem_image.mp hz
      rw [mem_product] at hIx
      have hspan := expTwoSpan_subset_nsmul h0X (hT'_sub.trans hT_sub)
        (mem_image.mpr ⟨I, hIx.1, rfl⟩)
      rw [hT'_card] at hspan
      rw [succ_nsmul]; exact add_mem_add hspan hIx.2
    have hnat : 2 ^ k * #X ≤ #((3 * k + 1) • X) := by
      calc 2 ^ k * #X = #(T'.powerset ×ˢ X) := by rw [card_product, card_powerset, hT'_card]
        _ = #((T'.powerset ×ˢ X).image f) := (card_image_of_injOn hfinj).symm
        _ ≤ #((3 * k + 1) • X) := card_le_card himg_sub
    have hreal : (2 : ℝ) ^ (k : ℝ) * (#X : ℝ) ≤ (#((3 * k + 1) • X) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    linarith
  have h02 : (0 : G) ∈ 2 • X := zero_mem_nsmul h0X
  have h0span : (0 : G) ∈ expTwoSpan T := mem_image.mpr ⟨∅, empty_mem_powerset T, sum_empty⟩
  have h3X_sub : 3 • X ⊆ expTwoSpan T + 2 • X := by
    intro z hz
    by_contra hz_not
    have hz_not_T : z ∉ T := fun hzT ↦ hz_not <| by
      have hz_span : z ∈ expTwoSpan T :=
        mem_image.mpr ⟨{z}, mem_powerset.mpr (singleton_subset_iff.mpr hzT), sum_singleton _ _⟩
      simpa using add_mem_add hz_span h02
    have hasym : ∀ {A B : Finset G} {a b : G}, A ⊆ insert z T → B ⊆ insert z T →
        z ∈ A → z ∉ B → a ∈ X → b ∈ X → (∑ t ∈ A, t) + a = (∑ t ∈ B, t) + b → False := by
      intro A B a b hA hB hzA hzB ha hb heq
      rw [← add_sum_erase A (fun t ↦ t) hzA, add_assoc] at heq
      have hA' : A.erase z ⊆ T := fun w hw ↦
        (mem_insert.mp (hA (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1
      have hB' : B ⊆ T := fun w hw ↦
        (mem_insert.mp (hB hw)).resolve_left (fun h ↦ hzB (h ▸ hw))
      have hz_eq : z = ((∑ t ∈ A.erase z, t) + ∑ t ∈ B, t) + (a + b) := by
        have hadd := congrArg (fun w ↦ w + ((∑ t ∈ A.erase z, t) + a)) heq
        rw [add_assoc, add_self_eq_zero_of_two_nsmul hG, add_zero] at hadd
        calc z = (∑ t ∈ B, t) + b + ((∑ t ∈ A.erase z, t) + a) := hadd
          _ = ((∑ t ∈ A.erase z, t) + ∑ t ∈ B, t) + (a + b) := by abel
      have hspan : (∑ t ∈ A.erase z, t) + ∑ t ∈ B, t ∈ expTwoSpan T := by
        rw [← expTwoSpan_add_self hG T]
        exact add_mem_add (mem_image.mpr ⟨A.erase z, mem_powerset.mpr hA', rfl⟩)
          (mem_image.mpr ⟨B, mem_powerset.mpr hB', rfl⟩)
      exact hz_not (hz_eq ▸ add_mem_add hspan (by rw [two_nsmul]; exact add_mem_add ha hb))
    have hT'_mem : insert z T ∈ ℱ := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz hT_sub), ?_⟩
      intro I hI J hJ x hx y hy heq
      rw [mem_powerset] at hI hJ
      by_cases hzI : z ∈ I <;> by_cases hzJ : z ∈ J
      · rw [← add_sum_erase I (fun t ↦ t) hzI, ← add_sum_erase J (fun t ↦ t) hzJ,
          add_assoc, add_assoc] at heq
        have hI' : I.erase z ⊆ T := fun w hw ↦
          (mem_insert.mp (hI (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1
        have hJ' : J.erase z ⊆ T := fun w hw ↦
          (mem_insert.mp (hJ (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1
        obtain ⟨hIJ, hxy⟩ := hT_indep _ (mem_powerset.mpr hI') _ (mem_powerset.mpr hJ')
          x hx y hy (add_left_cancel heq)
        exact ⟨by rw [← insert_erase hzI, ← insert_erase hzJ, hIJ], hxy⟩
      · exact (hasym hI hJ hzI hzJ hx hy heq).elim
      · exact (hasym hJ hI hzJ hzI hy hx heq.symm).elim
      · have hI' : I ⊆ T := fun w hw ↦ (mem_insert.mp (hI hw)).resolve_left (fun h ↦ hzI (h ▸ hw))
        have hJ' : J ⊆ T := fun w hw ↦ (mem_insert.mp (hJ hw)).resolve_left (fun h ↦ hzJ (h ▸ hw))
        exact hT_indep I (mem_powerset.mpr hI') J (mem_powerset.mpr hJ') x hx y hy heq
    have hle := hT_max (insert z T) hT'_mem
    rw [card_insert_of_notMem hz_not_T] at hle
    omega
  let U_fin : Finset G := expTwoSpan T + 2 • X
  have hU_add_X : U_fin + X ⊆ U_fin := by
    calc U_fin + X = expTwoSpan T + (2 • X + X) := by dsimp [U_fin]; rw [add_assoc]
      _ = expTwoSpan T + 3 • X := by rw [← succ_nsmul]
      _ ⊆ expTwoSpan T + (expTwoSpan T + 2 • X) := add_subset_add_left h3X_sub
      _ = (expTwoSpan T + expTwoSpan T) + 2 • X := (add_assoc _ _ _).symm
      _ = U_fin := by rw [expTwoSpan_add_self hG T]
  let U : AddSubgroup G :=
    { carrier := (U_fin : Set G)
      zero_mem' := mem_coe.mpr (by simpa using add_mem_add h0span h02)
      add_mem' := fun {a b} ha hb ↦ by
        rw [mem_coe] at ha hb ⊢
        obtain ⟨v, hv, y, hy, rfl⟩ := mem_add.mp hb
        rw [two_nsmul] at hy
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_add.mp hy
        have h2 := hU_add_X (add_mem_add (hU_add_X (add_mem_add ha hx₁)) hx₂)
        obtain ⟨w, hw, z, hz, hwz⟩ := mem_add.mp h2
        have hwv : w + v ∈ expTwoSpan T := by
          rw [← expTwoSpan_add_self hG T]; exact add_mem_add hw hv
        have heq : a + (v + (x₁ + x₂)) = (w + v) + z := by
          calc a + (v + (x₁ + x₂)) = ((a + x₁) + x₂) + v := by abel
            _ = (w + z) + v := by rw [← hwz]
            _ = (w + v) + z := by abel
        rw [heq]; exact add_mem_add hwv hz
      neg_mem' := fun {a} ha ↦ by rwa [neg_eq_self_of_two_nsmul hG] }
  have hX_U : X ⊆ U_fin := fun x hx ↦ by
    simpa using add_mem_add h0span
      (show x ∈ 2 • X by rw [two_nsmul]; simpa using add_mem_add hx h0X)
  have hU_sub : U_fin ⊆ (3 * k + 1) • X := by
    calc U_fin ⊆ (3 * #T) • X + 2 • X := add_subset_add_right (expTwoSpan_subset_nsmul h0X hT_sub)
      _ = (3 * #T + 2) • X := (add_nsmul X (3 * #T) 2).symm
      _ ⊆ (3 * k + 1) • X := nsmul_mono_of_zero_mem h0X (by omega)
  refine ⟨U, U_fin, rfl, hX_U, hU_sub, ?_⟩
  have hU_lt := (Nat.cast_le.mpr (card_le_card hU_sub)).trans_lt hcard
  have hm := mul_lt_mul_of_pos_left hU_lt (Real.rpow_pos_of_pos two_pos (-(k : ℝ)))
  rwa [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hm

end ChangCovering

/-! ### Section 3: Croot--Sisask empirical `L^{2p}` almost-periodicity -/

section CrootSisask

private lemma oddDoubleFactorial_le_two_mul_pow (p : ℕ) :
    TauCeti.oddDoubleFactorial p ≤ (2 * (p : ℝ)) ^ p := by
  induction p with
  | zero => simp [TauCeti.oddDoubleFactorial_zero]
  | succ k ih =>
    rw [TauCeti.oddDoubleFactorial_succ]
    have h2 : (2 * (k : ℝ)) ^ k ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
    calc TauCeti.oddDoubleFactorial k * (2 * (k : ℝ) + 1)
        ≤ (2 * (k : ℝ)) ^ k * (2 * ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul ih (by push_cast; linarith) (by positivity) (by positivity)
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ k * (2 * ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := (pow_succ _ k).symm

private lemma expect_pi_apply {α : Type*} [Fintype α] [Nonempty α]
    {d : ℕ} (i : Fin d) (g : α → ℝ) :
    (𝔼 a : Fin d → α, g (a i)) = 𝔼 s : α, g s := by
  classical
  let e : (Fin d → α) ≃ α × ({ j : Fin d // j ≠ i } → α) :=
    Equiv.piSplitAt i (fun _ : Fin d ↦ α)
  rw [Fintype.expect_equiv e (fun a ↦ g (a i)) (fun p ↦ g p.1) (fun _ ↦ rfl),
    ← univ_product_univ, expect_product]
  exact expect_congr rfl fun s _ ↦ by simp

private lemma rademacher_symmetrization_pow_two_mul {α : Type*} [Fintype α] [Nonempty α]
    {d p : ℕ} (hp : 1 ≤ p) (g : α → ℝ) :
    (𝔼 a : Fin d → α, |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p)) ≤
      𝔼 a : Fin d → α, 𝔼 a' : Fin d → α,
        𝔼 ε : Fin d → ℤˣ, |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p) := by
  classical
  have h2p_ge1 : (1 : ℝ) ≤ (2 * p : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * p)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin d → α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hjensen : ∀ a : Fin d → α,
      |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p) ≤
        𝔼 a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p) := by
    intro a
    have hmean : ∑ i : Fin d, (g (a i) - 𝔼 s : α, g s) =
        𝔼 a' : Fin d → α, ∑ i : Fin d, (g (a i) - g (a' i)) := by
      rw [expect_sum_comm]
      exact sum_congr rfl fun i _ ↦ by
        rw [expect_sub_distrib, expect_const univ_nonempty, expect_pi_apply i g]
    rw [hmean, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      abs_div, abs_of_pos hcard_pos, div_pow, div_le_div_iff₀ (pow_pos hcard_pos _) hcard_pos]
    have hrpow := Real.rpow_sum_le_const_mul_sum_rpow (s := (univ : Finset (Fin d → α)))
      (f := fun a' ↦ ∑ i : Fin d, (g (a i) - g (a' i))) h2p_ge1
    simp only [Real.rpow_natCast, card_univ] at hrpow
    have hexp : ((2 * p : ℕ) : ℝ) - 1 = ((2 * p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hexp, Real.rpow_natCast] at hrpow
    have hps : (Fintype.card (Fin d → α) : ℝ) ^ (2 * p - 1) * (Fintype.card (Fin d → α) : ℝ) =
        (Fintype.card (Fin d → α) : ℝ) ^ (2 * p) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc |∑ a' : Fin d → α, ∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p) *
            (Fintype.card (Fin d → α) : ℝ)
        ≤ (∑ a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))|) ^ (2 * p) *
            (Fintype.card (Fin d → α) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _) hcard_pos.le
      _ ≤ ((Fintype.card (Fin d → α) : ℝ) ^ (2 * p - 1) *
            ∑ a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p)) *
            (Fintype.card (Fin d → α) : ℝ) := mul_le_mul_of_nonneg_right hrpow hcard_pos.le
      _ = (∑ a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p)) *
            (Fintype.card (Fin d → α) : ℝ) ^ (2 * p) := by rw [← hps]; ring
  have hsign : ∀ ε : Fin d → ℤˣ,
      (𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p)) =
        𝔼 a : Fin d → α, 𝔼 a' : Fin d → α,
          |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p) := fun ε ↦ by
    let sw : (Fin d → α) × (Fin d → α) → (Fin d → α) × (Fin d → α) := fun q ↦
      (fun i ↦ if ε i = 1 then q.1 i else q.2 i, fun i ↦ if ε i = 1 then q.2 i else q.1 i)
    have hsw : Function.Involutive sw := fun q ↦ by ext i <;> simp only [sw] <;> split_ifs <;> rfl
    have hp_eq : ∀ Φ : (Fin d → α) × (Fin d → α) → ℝ,
        (𝔼 a, 𝔼 a', Φ (a, a')) = 𝔼 q, Φ q := fun _ ↦ by rw [← expect_product, univ_product_univ]
    rw [hp_eq (fun q ↦ |∑ i, (g (q.1 i) - g (q.2 i))| ^ (2 * p)),
      hp_eq (fun q ↦ |∑ i, ε i • (g (q.1 i) - g (q.2 i))| ^ (2 * p))]
    refine Fintype.expect_equiv hsw.toPerm _ _ fun q ↦ ?_
    congr 2
    refine sum_congr rfl fun i _ ↦ ?_
    rcases Int.units_eq_one_or (ε i) with h1 | hm1
    · simp [Function.Involutive.toPerm, sw, h1]
    · simp [Function.Involutive.toPerm, sw, hm1]
  calc (𝔼 a : Fin d → α, |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p))
      ≤ 𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p) :=
        expect_le_expect fun a _ ↦ hjensen a
    _ = 𝔼 _ε : Fin d → ℤˣ,
          𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p) :=
        (expect_const univ_nonempty _).symm
    _ = 𝔼 ε : Fin d → ℤˣ, 𝔼 a : Fin d → α, 𝔼 a' : Fin d → α,
          |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p) :=
        expect_congr rfl fun ε _ ↦ hsign ε
    _ = 𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, 𝔼 ε : Fin d → ℤˣ,
          |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p) := by
        rw [expect_comm]
        exact expect_congr rfl fun _ _ ↦ by rw [expect_comm]

private lemma expect_indicator_empirical_sub_avg_le {α : Type*} [Fintype α] [Nonempty α]
    {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) (g : α → ℝ) (hg01 : ∀ s, g s = 0 ∨ g s = 1) :
    (𝔼 a : Fin d → α, |(1 / (d : ℝ)) * ∑ i : Fin d, g (a i) - 𝔼 s : α, g s| ^ (2 * p)) ≤
      2 * ((2 * (p : ℝ)) / (d : ℝ)) ^ p * (𝔼 s : α, g s) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrew : ∀ a : Fin d → α,
      |(1 / (d : ℝ)) * ∑ i : Fin d, g (a i) - 𝔼 s : α, g s| ^ (2 * p) =
        (1 / (d : ℝ)) ^ (2 * p) * |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p) := fun a ↦ by
    have hsub : (1 / (d : ℝ)) * ∑ i : Fin d, g (a i) - 𝔼 s : α, g s =
        (1 / (d : ℝ)) * ∑ i : Fin d, (g (a i) - 𝔼 s : α, g s) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
      field_simp [hd_pos.ne']
    rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hd_pos), mul_pow]
  simp_rw [hrew, ← mul_expect]
  have hkhin : ∀ a a' : Fin d → α,
      (𝔼 ε : Fin d → ℤˣ, |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p)) ≤
        TauCeti.oddDoubleFactorial p * (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (g (a i) + g (a' i)) := by
    intro a a'
    have hk := TauCeti.expect_abs_sum_units_smul_pow_two_mul_le p (fun i ↦ g (a i) - g (a' i))
    have hnorm2 : ‖WithLp.toLp 2 (fun i : Fin d ↦ g (a i) - g (a' i))‖ ^ (2 * p) =
        (∑ i : Fin d, (g (a i) - g (a' i)) ^ 2) ^ p := by
      rw [pow_mul]
      simpa [Real.norm_eq_abs, sq_abs] using congrArg (· ^ p)
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ)
          (WithLp.toLp 2 (fun i : Fin d ↦ g (a i) - g (a' i))))
    rw [hnorm2] at hk
    have hpm := Real.rpow_sum_le_const_mul_sum_rpow (s := (univ : Finset (Fin d)))
      (f := fun i ↦ (g (a i) - g (a' i)) ^ 2) (by exact_mod_cast hp : (1 : ℝ) ≤ (p : ℕ))
    simp only [Real.rpow_natCast, card_univ, Fintype.card_fin] at hpm
    rw [show ((p : ℕ) : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) from by rw [Nat.cast_sub hp]; push_cast; ring,
      Real.rpow_natCast] at hpm
    have habs : ∀ i : Fin d, |(g (a i) - g (a' i)) ^ 2| = (g (a i) - g (a' i)) ^ 2 := fun _ ↦
      abs_of_nonneg (sq_nonneg _)
    simp_rw [habs] at hpm
    have hterm : ∀ i : Fin d, ((g (a i) - g (a' i)) ^ 2) ^ p ≤ g (a i) + g (a' i) := fun i ↦ by
      rcases hg01 (a i) with h1 | h1 <;> rcases hg01 (a' i) with h2 | h2 <;>
        simp [h1, h2, zero_pow (by omega : p ≠ 0)]
    calc _ ≤ TauCeti.oddDoubleFactorial p * (∑ i : Fin d, (g (a i) - g (a' i)) ^ 2) ^ p := hk
      _ ≤ TauCeti.oddDoubleFactorial p *
            ((d : ℝ) ^ (p - 1) * ∑ i : Fin d, ((g (a i) - g (a' i)) ^ 2) ^ p) :=
          mul_le_mul_of_nonneg_left hpm (TauCeti.oddDoubleFactorial_pos p).le
      _ ≤ TauCeti.oddDoubleFactorial p * ((d : ℝ) ^ (p - 1) * ∑ i : Fin d, (g (a i) + g (a' i))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hterm i) (by positivity))
            (TauCeti.oddDoubleFactorial_pos p).le
      _ = TauCeti.oddDoubleFactorial p * (d : ℝ) ^ (p - 1) *
            ∑ i : Fin d, (g (a i) + g (a' i)) := by ring
  have hsum_exp :
      (𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, ∑ i : Fin d, (g (a i) + g (a' i))) =
        2 * (d : ℝ) * (𝔼 s : α, g s) := by
    simp_rw [expect_sum_comm, expect_add_distrib, expect_const univ_nonempty, expect_pi_apply,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbound :
      (𝔼 a : Fin d → α, 𝔼 a' : Fin d → α,
          𝔼 ε : Fin d → ℤˣ, |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p)) ≤
        TauCeti.oddDoubleFactorial p * (d : ℝ) ^ (p - 1) * (2 * (d : ℝ) * 𝔼 s : α, g s) := by
    refine (expect_le_expect fun a _ ↦ expect_le_expect fun a' _ ↦ hkhin a a').trans_eq ?_
    simp_rw [← mul_expect]; rw [hsum_exp]
  have hg_nn : 0 ≤ 𝔼 s : α, g s := expect_nonneg fun s _ ↦ by
    rcases hg01 s with h | h <;> simp [h]
  have hd_pow : (d : ℝ) ^ (p - 1) * (d : ℝ) = (d : ℝ) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hcancel : (1 / (d : ℝ)) ^ (2 * p) * (d : ℝ) ^ p = (1 / (d : ℝ)) ^ p := by
    rw [two_mul, pow_add, mul_assoc, one_div, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero p hd_pos.ne'), mul_one]
  calc (1 / (d : ℝ)) ^ (2 * p) *
          𝔼 a : Fin d → α, |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p)
      ≤ (1 / (d : ℝ)) ^ (2 * p) *
          (TauCeti.oddDoubleFactorial p * (d : ℝ) ^ (p - 1) * (2 * (d : ℝ) * 𝔼 s : α, g s)) :=
        mul_le_mul_of_nonneg_left ((rademacher_symmetrization_pow_two_mul hp g).trans hbound)
          (by positivity)
    _ = 2 * (TauCeti.oddDoubleFactorial p * (1 / (d : ℝ)) ^ p) * (𝔼 s : α, g s) := by
        have h1 : (1 / (d : ℝ)) ^ (2 * p) * ((d : ℝ) ^ (p - 1) * (d : ℝ)) = (1 / (d : ℝ)) ^ p := by
          rw [hd_pow, hcancel]
        calc _ = 2 * TauCeti.oddDoubleFactorial p *
              ((1 / (d : ℝ)) ^ (2 * p) * ((d : ℝ) ^ (p - 1) * (d : ℝ))) * (𝔼 s : α, g s) := by ring
          _ = _ := by rw [h1]; ring
    _ ≤ 2 * ((2 * (p : ℝ)) ^ p * (1 / (d : ℝ)) ^ p) * (𝔼 s : α, g s) := by
        gcongr; exact oddDoubleFactorial_le_two_mul_pow p
    _ = 2 * ((2 * (p : ℝ)) / (d : ℝ)) ^ p * (𝔼 s : α, g s) := by rw [← mul_pow, mul_one_div]

private lemma lp_translate_nsmul_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {μ : G → ℝ} {X : Finset G} {q δ : ℝ} (hq : 1 ≤ q)
    (hX : ∀ x ∈ X, (∑ y : G, |μ (y + x) - μ y| ^ q) ^ (1 / q) ≤ δ)
    (n : ℕ) : ∀ x ∈ n • X, (∑ y : G, |μ (y + x) - μ y| ^ q) ^ (1 / q) ≤ (n : ℝ) * δ := by
  induction n with
  | zero =>
    intro x hx; rw [zero_nsmul, mem_zero] at hx; subst hx
    simp only [add_zero, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    rw [Real.zero_rpow (by linarith), sum_const_zero, Real.zero_rpow (by positivity)]
  | succ k ih =>
    intro x hx; rw [succ_nsmul] at hx; obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    have hsplit : ∀ y : G,
        μ (y + (u + v)) - μ y = (μ ((y + v) + u) - μ (y + v)) + (μ (y + v) - μ y) := fun y ↦ by
      rw [show y + (u + v) = (y + v) + u by abel]; ring
    simp_rw [hsplit]
    have htri := Real.Lp_add_le (s := (univ : Finset G))
      (f := fun y ↦ μ ((y + v) + u) - μ (y + v)) (g := fun y ↦ μ (y + v) - μ y) hq
    rw [Fintype.sum_equiv (Equiv.addRight v)
      (fun y ↦ |μ ((y + v) + u) - μ (y + v)| ^ q) (fun z ↦ |μ (z + u) - μ z| ^ q)
      (fun _ ↦ rfl)] at htri
    calc _ ≤ (∑ y : G, |μ (y + u) - μ y| ^ q) ^ (1 / q) +
              (∑ y : G, |μ (y + v) - μ y| ^ q) ^ (1 / q) := htri
      _ ≤ (k : ℝ) * δ + δ := add_le_add (ih u hu) (hX v hv)
      _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring

private lemma crootSisask_good_tuples {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype α] [Nonempty α] {B : Finset G} (hB_ne : B.Nonempty) (ι : α → G)
    {p m d : ℕ} (hp1 : 1 ≤ p) (hm : 1 ≤ m) (hd : d = 512 * p * m ^ 2) :
    let indB : G → ℝ := fun z ↦ if z ∈ B then 1 else 0
    let μ : G → ℝ := fun y ↦ 𝔼 s : α, indB (y + ι s)
    let emp : (Fin d → α) → G → ℝ :=
      fun a y ↦ (1 / (d : ℝ)) * ∑ i : Fin d, indB (y + ι (a i))
    ∃ Ω : Finset (Fin d → α),
      ((Fintype.card α : ℝ) ^ d) / 2 ≤ (#Ω : ℝ) ∧
      ∀ a ∈ Ω, (∑ y : G, |emp a y - μ y| ^ (2 * p : ℝ)) ^ (1 / (2 * p : ℝ)) ≤
        (1 / (8 * (m : ℝ))) * (#B : ℝ) ^ (1 / (2 * p : ℝ)) := by
  intro indB μ emp
  have hd1 : 1 ≤ d := by have : 1 ≤ m ^ 2 := one_le_pow₀ hm; rw [hd]; nlinarith
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hsum_μ : ∑ y : G, μ y = (#B : ℝ) := by
    dsimp [μ]; rw [← expect_sum_comm]
    have hinner : ∀ s : α, ∑ y : G, indB (y + ι s) = (#B : ℝ) := fun s ↦ by
      rw [Fintype.sum_equiv (Equiv.addRight (ι s)) (fun y ↦ indB (y + ι s)) indB fun _ ↦ rfl]
      simp only [indB, sum_boole, filter_mem_eq_inter, univ_inter]
    exact (expect_congr rfl fun s _ ↦ hinner s).trans (expect_const univ_nonempty _)
  let R : ℝ := ((2 * (p : ℝ)) / (d : ℝ)) ^ p * (#B : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hE_tot : (𝔼 a : Fin d → α, ∑ y : G, |emp a y - μ y| ^ (2 * p)) ≤ 2 * R := by
    rw [expect_sum_comm]
    calc ∑ y : G, 𝔼 a : Fin d → α, |emp a y - μ y| ^ (2 * p)
        ≤ ∑ y : G, 2 * ((2 * (p : ℝ)) / (d : ℝ)) ^ p * μ y := sum_le_sum fun y _ ↦
          expect_indicator_empirical_sub_avg_le hd1 hp1 (fun s : α ↦ indB (y + ι s))
            (fun _ ↦ by dsimp [indB]; split_ifs <;> simp)
      _ = 2 * R := by rw [← mul_sum, hsum_μ]; dsimp [R]; ring
  let _ : DecidablePred (fun a : Fin d → α ↦ ∑ y : G, |emp a y - μ y| ^ (2 * p) ≤ 4 * R) :=
    Classical.decPred _
  let Ω : Finset (Fin d → α) :=
    univ.filter (fun a ↦ ∑ y : G, |emp a y - μ y| ^ (2 * p) ≤ 4 * R)
  refine ⟨Ω, ?_, ?_⟩
  · let _ : DecidableEq (Fin d → α) := Classical.decEq _
    have hcard_pi : (Fintype.card (Fin d → α) : ℝ) = (Fintype.card α : ℝ) ^ d := by simp
    have hsub : (#(univ \ Ω) : ℝ) = (Fintype.card (Fin d → α) : ℝ) - (#Ω : ℝ) := by
      rw [card_sdiff_of_subset (subset_univ Ω), card_univ, Nat.cast_sub (card_le_univ Ω)]
    have hbad : (4 * R) * ((Fintype.card (Fin d → α) : ℝ) - (#Ω : ℝ)) ≤
        ∑ a : Fin d → α, ∑ y : G, |emp a y - μ y| ^ (2 * p) := by
      rw [← hsub, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun a ha ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
      rw [mem_sdiff, mem_filter] at ha; push Not at ha; exact (ha.2 (mem_univ a)).le
    have htot : (∑ a : Fin d → α, ∑ y : G, |emp a y - μ y| ^ (2 * p)) ≤
        (2 * R) * (Fintype.card (Fin d → α) : ℝ) := by
      rwa [Fintype.expect_eq_sum_div_card,
        div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hE_tot
    rw [hcard_pi] at hbad htot; nlinarith
  · intro a ha
    have h4R_le : 4 * R ≤ (1 / (8 * (m : ℝ))) ^ (2 * p) * (#B : ℝ) := by
      have h2p_ge2 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * p) :=
        (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      have hratio : (2 * (p : ℝ)) / (d : ℝ) = (1 / (16 * (m : ℝ))) ^ 2 := by
        rw [hd]; push_cast
        field_simp [(Nat.cast_pos.mpr hp1).ne', (Nat.cast_pos.mpr hm).ne']; ring
      dsimp [R]; rw [hratio, ← pow_mul]
      calc 4 * ((1 / (16 * (m : ℝ))) ^ (2 * p) * (#B : ℝ))
          ≤ (2 : ℝ) ^ (2 * p) * ((1 / (16 * (m : ℝ))) ^ (2 * p) * (#B : ℝ)) :=
            mul_le_mul_of_nonneg_right h2p_ge2 (by positivity)
        _ = (1 / (8 * (m : ℝ))) ^ (2 * p) * (#B : ℝ) := by
            rw [← mul_assoc, ← mul_pow]; congr 2; ring
    have hsum_le : ∑ y : G, |emp a y - μ y| ^ (2 * p : ℝ) ≤
        (1 / (8 * (m : ℝ))) ^ (2 * p : ℝ) * (#B : ℝ) := by
      rw [show (2 * p : ℝ) = ((2 * p : ℕ) : ℝ) by push_cast; rfl]
      simp_rw [Real.rpow_natCast]
      exact (mem_filter.mp ha).2.trans h4R_le
    calc (∑ y : G, |emp a y - μ y| ^ (2 * p : ℝ)) ^ (1 / (2 * p : ℝ))
        ≤ ((1 / (8 * (m : ℝ))) ^ (2 * p : ℝ) * (#B : ℝ)) ^ (1 / (2 * p : ℝ)) :=
          Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) hsum_le (by positivity)
      _ = (1 / (8 * (m : ℝ))) * (#B : ℝ) ^ (1 / (2 * p : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hB_pos.le, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel (by positivity : (2 * p : ℝ) ≠ 0), Real.rpow_one]

/-- **Croot--Sisask almost-periodicity in finite exponent-$2$ abelian groups**:
given `0 ∈ S`, `0 ∈ T` with relative doubling `|S + T| ≤ L |S|` (`L ≥ 1`) and doubling
`|2 • S| ≤ M |S|` (`M ≥ 1`), and an integer `m ≥ 1`, there exists `X` with `0 ∈ X`,
`m • X ⊆ 4 • S`, and `|X| ≥ exp(-(d * log L + 1)) * |T|` where
`d = 512 * max 1 ⌈log M⌉₊ * m ^ 2`. -/
theorem exists_crootSisask_almostPeriod_of_card_add_le
    {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (hG : ∀ y : G, 2 • y = 0) {S T : Finset G} (h0S : (0 : G) ∈ S) (h0T : (0 : G) ∈ T)
    {L M : ℝ} (hL1 : 1 ≤ L) (hM1 : 1 ≤ M)
    (hST : (#(S + T) : ℝ) ≤ L * (#S : ℝ)) (h2S : (#(2 • S) : ℝ) ≤ M * (#S : ℝ))
    {m : ℕ} (hm : 1 ≤ m) :
    let p : ℕ := max 1 ⌈Real.log M⌉₊
    let d : ℕ := 512 * p * m ^ 2
    ∃ X : Finset G,
      (0 : G) ∈ X ∧
      m • X ⊆ 4 • S ∧
      Real.exp (-((d : ℝ) * Real.log L + 1)) * (#T : ℝ) ≤ (#X : ℝ) := by
  cases nonempty_fintype G
  intro p d
  have hp1 : 1 ≤ p := le_max_left 1 _
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hT_ne : T.Nonempty := ⟨0, h0T⟩
  have : Nonempty { s : G // s ∈ S } := ⟨⟨0, h0S⟩⟩
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hT_pos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT_ne.card_pos
  let B : Finset G := 2 • S
  have hB_ne : B.Nonempty := ⟨0, zero_mem_nsmul h0S⟩
  let indB (z : G) : ℝ := if z ∈ B then 1 else 0
  let μ (y : G) : ℝ := 𝔼 s : { s : G // s ∈ S }, indB (y + s.val)
  let emp (a : Fin d → { s : G // s ∈ S }) (y : G) : ℝ :=
    (1 / (d : ℝ)) * ∑ i : Fin d, indB (y + (a i).val)
  obtain ⟨Ω, hΩ_card', hΩ_lp⟩ :=
    crootSisask_good_tuples hB_ne (Subtype.val : { s : G // s ∈ S } → G) hp1 hm rfl
  have hΩ_card : ((#S : ℝ) ^ d) / 2 ≤ (#Ω : ℝ) := by
    simpa [Fintype.card_coe] using hΩ_card'
  -- Pigeonhole `(a, t) ↦ (a i + t)` over `W = (S + T)^d`
  let φ : (Fin d → { s : G // s ∈ S }) × G → (Fin d → G) := fun q i ↦ (q.1 i).val + q.2
  let W : Finset (Fin d → G) := Fintype.piFinset (fun _ : Fin d ↦ S + T)
  have hW_ne : W.Nonempty := ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦ by
    simpa using add_mem_add h0S h0T⟩
  have hW_card : (#W : ℝ) = (#(S + T) : ℝ) ^ d := by
    exact_mod_cast (show #W = (#(S + T)) ^ d by simp [W, Fintype.card_piFinset])
  have hfib_sum : ∑ w ∈ W, #((Ω ×ˢ T).filter (fun q ↦ φ q = w)) = #Ω * #T := by
    rw [← card_product, ← card_eq_sum_card_fiberwise fun q hq ↦
      Fintype.mem_piFinset.mpr fun i ↦ add_mem_add (q.1 i).property (mem_product.mp hq).2]
  have havg_w : ∃ w ∈ W, (#Ω : ℝ) * (#T : ℝ) ≤
      (#W : ℝ) * (#((Ω ×ˢ T).filter (fun q ↦ φ q = w)) : ℝ) := by
    by_contra hall; push Not at hall
    have hlt := sum_lt_sum_of_nonempty hW_ne hall
    rw [← mul_sum, sum_const, nsmul_eq_mul,
      show (∑ w ∈ W, (#((Ω ×ˢ T).filter (fun q ↦ φ q = w)) : ℝ)) = (#Ω : ℝ) * (#T : ℝ) from by
        exact_mod_cast hfib_sum] at hlt
    linarith
  obtain ⟨w, _, hw_le⟩ := havg_w
  let X₀ : Finset G := T.filter (fun t ↦ ∃ a ∈ Ω, φ (a, t) = w)
  have hfib_le_X₀ : #((Ω ×ˢ T).filter (fun q ↦ φ q = w)) ≤ #X₀ := by
    have hinj : Set.InjOn Prod.snd
        (((Ω ×ˢ T).filter (fun q ↦ φ q = w) : Finset ((Fin d → { s : G // s ∈ S }) × G)) :
          Set ((Fin d → { s : G // s ∈ S }) × G)) := by
      intro q₁ hq₁ q₂ hq₂ hsnd
      rw [mem_coe, mem_filter] at hq₁ hq₂
      refine Prod.ext (funext fun i ↦ Subtype.ext ?_) hsnd
      have h1 : (q₁.1 i).val + q₁.2 = w i := congrFun hq₁.2 i
      have h2 : (q₂.1 i).val + q₁.2 = w i := by simpa [hsnd] using congrFun hq₂.2 i
      exact add_right_cancel (h1.trans h2.symm)
    refine (card_image_of_injOn hinj).symm.trans_le (card_le_card fun t ht ↦ ?_)
    obtain ⟨⟨a, t'⟩, hm', rfl⟩ := mem_image.mp ht
    rw [mem_filter, mem_product] at hm'
    exact mem_filter.mpr ⟨hm'.1.2, a, hm'.1.1, hm'.2⟩
  have hX₀_card : Real.exp (-((d : ℝ) * Real.log L + 1)) * (#T : ℝ) ≤ (#X₀ : ℝ) := by
    have hL_pos : 0 < L := zero_lt_one.trans_le hL1
    have hW_le : (#W : ℝ) ≤ L ^ d * (#S : ℝ) ^ d := by
      rw [hW_card, ← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hST d
    have h1 : (#S : ℝ) ^ d / 2 * (#T : ℝ) ≤ L ^ d * (#S : ℝ) ^ d * (#X₀ : ℝ) :=
      (mul_le_mul_of_nonneg_right hΩ_card hT_pos.le).trans
        (hw_le.trans (mul_le_mul hW_le (Nat.cast_le.mpr hfib_le_X₀) (Nat.cast_nonneg _)
          (by positivity)))
    have h2 : (#T : ℝ) / (2 * L ^ d) ≤ (#X₀ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) < (#S : ℝ) ^ d := pow_pos hS_pos d; nlinarith
    have hexp_le : Real.exp (-((d : ℝ) * Real.log L + 1)) ≤ 1 / (2 * L ^ d) := by
      have hLd : L ^ d = Real.exp ((d : ℝ) * Real.log L) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos, mul_comm]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [hLd, one_div, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← mul_inv]
      exact inv_anti₀ (by positivity)
        ((mul_le_mul_of_nonneg_right h2e (Real.exp_pos ((d : ℝ) * Real.log L)).le).trans_eq
          (mul_comm _ _))
    exact ((mul_le_mul_of_nonneg_right hexp_le hT_pos.le).trans_eq
      (one_div_mul_eq_div _ _)).trans h2
  obtain ⟨t₀, ht₀⟩ : X₀.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (Real.exp_pos _) hT_pos).trans_le hX₀_card))
  let X : Finset G := X₀.image (t₀ + ·)
  have h0X : (0 : G) ∈ X := mem_image.mpr ⟨t₀, ht₀, add_self_eq_zero_of_two_nsmul hG t₀⟩
  have hX_card : #X = #X₀ := card_image_of_injective X₀ (add_right_injective t₀)
  have h2p_gt1 : (1 : ℝ) < (2 * p : ℝ) := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    linarith
  have hX_ap : ∀ x ∈ X,
      (∑ y : G, |μ (y + x) - μ y| ^ (2 * p : ℝ)) ^ (1 / (2 * p : ℝ)) ≤
        (1 / (4 * (m : ℝ))) * (#B : ℝ) ^ (1 / (2 * p : ℝ)) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨a, haΩ, ha_eq⟩ := (mem_filter.mp ht).2
    obtain ⟨a₀, ha₀Ω, ha₀_eq⟩ := (mem_filter.mp ht₀).2
    have hshift_emp : ∀ y : G, emp a (y + (t₀ + t)) = emp a₀ y := fun y ↦ by
      dsimp [emp]; congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      have h1 : (a i).val + t = w i := congrFun ha_eq i
      have h2 : (a₀ i).val + t₀ = w i := congrFun ha₀_eq i
      have hcoord : (t₀ + t) + (a i).val = (a₀ i).val := by
        calc (t₀ + t) + (a i).val = ((a i).val + t) + t₀ := by abel
          _ = ((a₀ i).val + t₀) + t₀ := by rw [h1, h2]
          _ = (a₀ i).val := by rw [add_assoc, add_self_eq_zero_of_two_nsmul hG, add_zero]
      rw [add_assoc, hcoord]
    simp_rw [show ∀ y : G, μ (y + (t₀ + t)) - μ y =
        (μ (y + (t₀ + t)) - emp a (y + (t₀ + t))) + (emp a₀ y - μ y) from fun y ↦ by
      rw [hshift_emp y]; ring]
    have htri := Real.Lp_add_le (s := (univ : Finset G))
      (f := fun y ↦ μ (y + (t₀ + t)) - emp a (y + (t₀ + t)))
      (g := fun y ↦ emp a₀ y - μ y) h2p_gt1.le
    rw [Fintype.sum_equiv (Equiv.addRight (t₀ + t))
      (fun y ↦ |μ (y + (t₀ + t)) - emp a (y + (t₀ + t))| ^ (2 * p : ℝ))
      (fun z ↦ |emp a z - μ z| ^ (2 * p : ℝ))
      (fun _ ↦ by rw [abs_sub_comm]; rfl)] at htri
    exact htri.trans ((add_le_add (hΩ_lp a haΩ) (hΩ_lp a₀ ha₀Ω)).trans_eq (by ring))
  have hmX_sub : m • X ⊆ 4 • S := by
    intro x hx
    have hlp : (∑ y : G, |μ (y + x) - μ y| ^ (2 * p : ℝ)) ^ (1 / (2 * p : ℝ)) ≤
        (1 / 4 : ℝ) * (#B : ℝ) ^ (1 / (2 * p : ℝ)) :=
      (lp_translate_nsmul_le h2p_gt1.le hX_ap m x hx).trans_eq (by
        field_simp [(Nat.cast_pos.mpr hm).ne'])
    let q : ℝ := Real.conjExponent (2 * p : ℝ)
    have hconj : Real.HolderConjugate (2 * p : ℝ) q := Real.HolderConjugate.conjExponent h2p_gt1
    have hM_root : M ^ (1 / (2 * p : ℝ)) ≤ 2 := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hM1)]
      have hlog_le : Real.log M ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hexp_le : Real.log M * (1 / (2 * p : ℝ)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.exp_le_exp.mpr hexp_le).trans hhalf
    have hdiff_le : ∑ y ∈ S, (μ y - μ (y + x)) ≤ (1 / 2 : ℝ) * (#S : ℝ) := by
      have hholder := Real.inner_le_Lp_mul_Lq (s := S)
        (f := fun y ↦ μ y - μ (y + x)) (g := fun _ ↦ (1 : ℝ)) hconj
      have hq_norm : (∑ _y ∈ S, |(1 : ℝ)| ^ q) ^ (1 / q) = (#S : ℝ) ^ (1 - 1 / (2 * p : ℝ)) := by
        simp only [abs_one, Real.one_rpow, sum_const, nsmul_eq_mul, mul_one]
        congr 1; rw [one_div, one_div]; linarith [hconj.inv_add_inv_eq_one]
      have hlp_S : (∑ y ∈ S, |μ y - μ (y + x)| ^ (2 * p : ℝ)) ^ (1 / (2 * p : ℝ)) ≤
          (1 / 4 : ℝ) * (#B : ℝ) ^ (1 / (2 * p : ℝ)) := by
        refine (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)).trans hlp
        exact (sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]).trans_le
          (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ ↦ by positivity)
      calc ∑ y ∈ S, (μ y - μ (y + x))
          = ∑ y ∈ S, (μ y - μ (y + x)) * 1 := by simp
        _ ≤ ((1 / 4 : ℝ) * (#B : ℝ) ^ (1 / (2 * p : ℝ))) * (#S : ℝ) ^ (1 - 1 / (2 * p : ℝ)) :=
            hholder.trans (by rw [hq_norm]; exact mul_le_mul_of_nonneg_right hlp_S (by positivity))
        _ ≤ ((1 / 4 : ℝ) * (M * (#S : ℝ)) ^ (1 / (2 * p : ℝ))) *
              (#S : ℝ) ^ (1 - 1 / (2 * p : ℝ)) := by gcongr
        _ = (1 / 4 : ℝ) * M ^ (1 / (2 * p : ℝ)) * (#S : ℝ) := by
            rw [Real.mul_rpow (zero_lt_one.trans_le hM1).le hS_pos.le, mul_assoc, mul_assoc,
              ← Real.rpow_add hS_pos, add_sub_cancel, Real.rpow_one]; ring
        _ ≤ (1 / 4 : ℝ) * 2 * (#S : ℝ) := by gcongr
        _ = (1 / 2 : ℝ) * (#S : ℝ) := by ring
    have hsum_on_S : ∑ y ∈ S, μ y = (#S : ℝ) := by
      have h1 : ∀ y ∈ S, μ y = 1 := fun y hy ↦ by
        have hmem : ∀ s : { s : G // s ∈ S }, indB (y + s.val) = 1 := fun s ↦ by
          dsimp [indB, B]; rw [ite_eq_left_iff]
          exact fun hnot ↦ (hnot (by rw [two_nsmul]; exact add_mem_add hy s.property)).elim
        dsimp [μ]
        exact (expect_congr rfl fun s _ ↦ hmem s).trans (expect_const univ_nonempty 1)
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hpos_shift : 0 < ∑ y ∈ S, μ (y + x) := by
      rw [sum_sub_distrib, hsum_on_S] at hdiff_le; linarith
    obtain ⟨y, hyS, hμ_pos⟩ : ∃ y ∈ S, 0 < μ (y + x) := by
      by_contra h; push Not at h; linarith [sum_nonpos h]
    obtain ⟨s, hs_pos⟩ : ∃ s : { s : G // s ∈ S }, 0 < indB (y + x + s.val) := by
      by_contra h; push Not at h
      have hle : μ (y + x) ≤ 0 := by
        change (𝔼 s : { s : G // s ∈ S }, indB (y + x + s.val)) ≤ 0
        rw [Fintype.expect_eq_sum_div_card]
        exact div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun s _ ↦ h s) (Nat.cast_nonneg _)
      linarith
    have hmemB : y + x + s.val ∈ 2 • S := by
      by_contra hnot
      dsimp [indB, B] at hs_pos
      simp only [hnot, ↓reduceIte] at hs_pos
      linarith
    have hx_eq : x = (y + x + s.val) + (y + s.val) := by
      calc x = x + (y + y) + (s.val + s.val) := by
            rw [add_self_eq_zero_of_two_nsmul hG y, add_self_eq_zero_of_two_nsmul hG s.val,
              add_zero, add_zero]
        _ = (y + x + s.val) + (y + s.val) := by abel
    rw [hx_eq, show 4 • S = 2 • S + 2 • S from by rw [← add_nsmul]]
    exact add_mem_add hmemB (by rw [two_nsmul]; exact add_mem_add hyS s.property)
  exact ⟨X, h0X, hmX_sub, by rwa [hX_card]⟩

end CrootSisask

/-! ### Section 4: Multi-scale relative-doubling regularization -/

section MultiScaleRegularization

private lemma card_nsmul_le_exp_mul_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hAK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) (n : ℕ) :
    (#(n • A) : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (max K (Real.exp 1))) * (#A : ℝ) := by
  let K₁ : ℝ := max K (Real.exp 1)
  have hK₁_pos : 0 < K₁ := (Real.exp_pos 1).trans_le (le_max_right K _)
  rw [show Real.exp ((n : ℝ) * Real.log K₁) = K₁ ^ n from by
    rw [mul_comm, ← Real.rpow_def_of_pos hK₁_pos, Real.rpow_natCast]]
  rcases eq_or_ne n 0 with rfl | _
  · simpa using (Nat.one_le_cast (α := ℝ)).mpr hA.card_pos
  · have hpr : (#(n • A) : ℝ) ≤ ((#(A + A) : ℝ) / (#A : ℝ)) ^ n * (#A : ℝ) := by
      have h : ((#(n • A) : ℚ≥0) : ℝ) ≤
          (((#(A + A) : ℚ≥0) / (#A : ℚ≥0)) ^ n * (#A : ℚ≥0) : ℝ) := by
        exact_mod_cast pluennecke_ruzsa_inequality_nsmul_add hA A n
      simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using h
    have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hdiv : (#(A + A) : ℝ) / (#A : ℝ) ≤ K₁ :=
      ((div_le_iff₀ hA_pos).mpr hAK).trans (le_max_left K _)
    exact hpr.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv n) hA_pos.le)

private lemma card_two_nsmul_le_exp_of_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A S : Finset G} (hA : A.Nonempty) {K : ℝ} (hAK : (#(A + A) : ℝ) ≤ K * (#A : ℝ))
    (hAS : A ⊆ S) {r : ℕ} (hS_sub : S ⊆ r • A) :
    (#(2 • S) : ℝ) ≤ Real.exp (2 * (r : ℝ) * Real.log (max K (Real.exp 1))) * (#S : ℝ) := by
  have h2S_sub : 2 • S ⊆ (2 * r) • A := by
    calc 2 • S ⊆ 2 • (r • A) := by gcongr
      _ = (2 * r) • A := (mul_nsmul' A 2 r).symm
  have h1 := (Nat.cast_le.mpr (card_le_card h2S_sub)).trans
    (card_nsmul_le_exp_mul_card hA hAK (2 * r))
  rw [show ((2 * r : ℕ) : ℝ) * Real.log (max K (Real.exp 1)) =
    2 * (r : ℝ) * Real.log (max K (Real.exp 1)) by push_cast; ring] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hAS)) (Real.exp_pos _).le)

private lemma regularization_step_loss_le {j t : ℕ} (hj_le : j + 1 ≤ t) {u : ℝ} (hu1 : 1 ≤ u) :
    let M : ℝ := Real.exp (2 * (5 : ℝ) ^ j * u)
    let L : ℝ := Real.exp (u ^ (1 - (j : ℝ) / (t : ℝ)))
    let mj : ℕ := ⌈(5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))⌉₊
    ((512 * max 1 ⌈Real.log M⌉₊ * mj ^ 2 : ℕ) : ℝ) * Real.log L + 1 ≤
      160000 * (125 : ℝ) ^ j * u ^ (3 + 1 / (t : ℝ)) := by
  intro M L mj
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h5j : (1 : ℝ) ≤ (5 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h5j1 : (1 : ℝ) ≤ (5 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
  have hur : (1 : ℝ) ≤ u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ)) := Real.one_le_rpow hu1 (by positivity)
  have hlogM : Real.log M = 2 * (5 : ℝ) ^ j * u := Real.log_exp _
  have hlogL : Real.log L = u ^ (1 - (j : ℝ) / (t : ℝ)) := Real.log_exp _
  have hp_le : ((max 1 ⌈Real.log M⌉₊ : ℕ) : ℝ) ≤ 3 * (5 : ℝ) ^ j * u := by
    have h1 : (1 : ℝ) ≤ (5 : ℝ) ^ j * u := one_le_mul_of_one_le_of_one_le h5j hu1
    have hceil : (⌈Real.log M⌉₊ : ℝ) ≤ 2 * (5 : ℝ) ^ j * u + 1 := by
      rw [hlogM]; exact (Nat.ceil_lt_add_one (by positivity)).le
    rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
  have hmj_le : (mj : ℝ) ≤ 2 * (5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ)) :=
      one_le_mul_of_one_le_of_one_le h5j1 hur
    have hlt := (Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ (5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ)))).le
    dsimp [mj]; linarith
  have hmj2 : ((mj ^ 2 : ℕ) : ℝ) ≤
      100 * (25 : ℝ) ^ j * (u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))) ^ 2 := by
    rw [Nat.cast_pow]
    calc (mj : ℝ) ^ 2
        ≤ (2 * (5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg mj) hmj_le 2
      _ = 4 * ((5 : ℝ) ^ (j + 1)) ^ 2 * (u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))) ^ 2 := by ring
      _ = 100 * (25 : ℝ) ^ j * (u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))) ^ 2 := by
          have h5sq : ((5 : ℝ) ^ (j + 1)) ^ 2 = 25 * (25 : ℝ) ^ j := by
            rw [← pow_mul, mul_comm (j + 1) 2, pow_mul, pow_succ]; norm_num; ring
          rw [h5sq]; ring
  have hu_pow_eq :
      u * (u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))) ^ 2 * u ^ (1 - (j : ℝ) / (t : ℝ)) =
        u ^ (2 + ((j : ℝ) + 2) / (t : ℝ)) := by
    rw [sq, ← Real.rpow_add hu_pos, mul_assoc, ← Real.rpow_add hu_pos,
      ← Real.rpow_one_add' hu_pos.le]
    · congr 1; push_cast; field_simp [ht_pos.ne']; ring
    · have h1 : (0 : ℝ) ≤ 1 - (j : ℝ) / (t : ℝ) := by
        rw [sub_nonneg, div_le_one ht_pos]; exact_mod_cast (Nat.le_of_succ_le hj_le)
      positivity
  have hexp_le : 2 + ((j : ℝ) + 2) / (t : ℝ) ≤ 3 + 1 / (t : ℝ) := by
    have hj1 : ((j : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast hj_le
    have hdiv : ((j : ℝ) + 2) / (t : ℝ) ≤ ((t : ℝ) + 1) / (t : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) ht_pos.le
    have heq : (3 : ℝ) + 1 / (t : ℝ) = 2 + ((t : ℝ) + 1) / (t : ℝ) := by
      field_simp [ht_pos.ne']; ring
    linarith
  have h125j : (5 : ℝ) ^ j * (25 : ℝ) ^ j = (125 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have hge1 : (1 : ℝ) ≤ (125 : ℝ) ^ j * u ^ (3 + 1 / (t : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow hu1 (by positivity))
  have hmain : ((512 * max 1 ⌈Real.log M⌉₊ * mj ^ 2 : ℕ) : ℝ) * Real.log L ≤
      153600 * (125 : ℝ) ^ j * u ^ (3 + 1 / (t : ℝ)) := by
    rw [hlogL]
    calc ((512 * max 1 ⌈Real.log M⌉₊ * mj ^ 2 : ℕ) : ℝ) * u ^ (1 - (j : ℝ) / (t : ℝ))
        = 512 * ((max 1 ⌈Real.log M⌉₊ : ℕ) : ℝ) * ((mj ^ 2 : ℕ) : ℝ) *
            u ^ (1 - (j : ℝ) / (t : ℝ)) := by push_cast; ring
      _ ≤ 512 * (3 * (5 : ℝ) ^ j * u) *
            (100 * (25 : ℝ) ^ j * (u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))) ^ 2) *
            u ^ (1 - (j : ℝ) / (t : ℝ)) := by gcongr
      _ = 153600 * ((5 : ℝ) ^ j * (25 : ℝ) ^ j) *
            (u * (u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))) ^ 2 * u ^ (1 - (j : ℝ) / (t : ℝ))) := by ring
      _ = 153600 * (125 : ℝ) ^ j * u ^ (2 + ((j : ℝ) + 2) / (t : ℝ)) := by rw [h125j, hu_pow_eq]
      _ ≤ 153600 * (125 : ℝ) ^ j * u ^ (3 + 1 / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 hexp_le) (by positivity)
  linarith

/-- **Multi-scale relative-doubling regularization (Sanders's iterative Croot--Sisask descent)**:
given `0 ∈ A` with `|A + A| ≤ K |A|` in a finite exponent-$2$ abelian group and an integer depth
`t ≥ 1`, there exist finite subsets `S, T` with `0 ∈ S`, `0 ∈ T`, `A ⊆ S ⊆ (5 ^ t) • A`,
constant relative doubling `|S + T| ≤ e |S|`, and
`|T| ≥ exp(-1300 * 125 ^ t * (log max(K, e)) ^ (3 + 1 / t)) * |A|`. -/
theorem exists_relative_doubling_regularization_of_card_add_le
    {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (hG : ∀ y : G, 2 • y = 0) {A : Finset G} (h0A : (0 : G) ∈ A)
    {K : ℝ} (hAK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) {t : ℕ} (ht : 1 ≤ t) :
    ∃ (S T : Finset G),
      (0 : G) ∈ S ∧
      (0 : G) ∈ T ∧
      A ⊆ S ∧
      S ⊆ (5 ^ t) • A ∧
      (#(S + T) : ℝ) ≤ Real.exp 1 * (#S : ℝ) ∧
      Real.exp (-1300 * (125 : ℝ) ^ t *
        (Real.log (max K (Real.exp 1))) ^ (3 + 1 / (t : ℝ))) * (#A : ℝ) ≤ (#T : ℝ) := by
  let K₁ : ℝ := max K (Real.exp 1)
  let u : ℝ := Real.log K₁
  have hK₁_pos : 0 < K₁ := (Real.exp_pos 1).trans_le (le_max_right K _)
  have hu1 : 1 ≤ u :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_max_right K _))
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hA_ne : A.Nonempty := ⟨0, h0A⟩
  have hind : ∀ j : ℕ, j ≤ t →
      ∃ (S T : Finset G),
        (0 : G) ∈ S ∧ (0 : G) ∈ T ∧ A ⊆ S ∧ S ⊆ (5 ^ j) • A ∧
        (#(S + T) : ℝ) ≤ Real.exp (u ^ (1 - (j : ℝ) / (t : ℝ))) * (#S : ℝ) ∧
        Real.exp (-160000 * (∑ i ∈ range j, (125 : ℝ) ^ i) * u ^ (3 + 1 / (t : ℝ))) * (#A : ℝ) ≤
          (#T : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨A, A, h0A, h0A, Subset.rfl, by simp, ?_, by simp⟩
      rw [Nat.cast_zero, zero_div, sub_zero, Real.rpow_one, Real.exp_log hK₁_pos]
      exact hAK.trans (mul_le_mul_of_nonneg_right (le_max_left K _) (Nat.cast_nonneg _))
    | succ j ih =>
      intro hj_le
      obtain ⟨S, T, h0S, h0T, hAS, hS_sub, hST, hT_card⟩ := ih (Nat.le_of_succ_le hj_le)
      let L : ℝ := Real.exp (u ^ (1 - (j : ℝ) / (t : ℝ)))
      let M : ℝ := Real.exp (2 * (5 : ℝ) ^ j * u)
      have h2S : (#(2 • S) : ℝ) ≤ M * (#S : ℝ) := by
        simpa [M, Nat.cast_pow] using card_two_nsmul_le_exp_of_subset hA_ne hAK hAS hS_sub
      let mj : ℕ := ⌈(5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))⌉₊
      have hmj_ge : (5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ)) ≤ (mj : ℝ) :=
        Nat.le_ceil _
      have hmj1 : 1 ≤ mj := by
        have h1 : (1 : ℝ) ≤ (5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ)) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
            (Real.one_le_rpow hu1 (by positivity))
        exact_mod_cast (h1.trans hmj_ge)
      obtain ⟨X, h0X, hmjX_sub, hX_card⟩ := exists_crootSisask_almostPeriod_of_card_add_le
        hG h0S h0T (Real.one_le_exp (Real.rpow_nonneg hu_pos.le _))
        (Real.one_le_exp (by positivity)) hST h2S hmj1
      have hSmjX_sub : S + mj • X ⊆ (5 ^ (j + 1)) • A := by
        calc S + mj • X ⊆ S + 4 • S := add_subset_add_left hmjX_sub
          _ = 5 • S := (succ_nsmul' S 4).symm
          _ ⊆ 5 • ((5 ^ j) • A) := by gcongr
          _ = (5 ^ (j + 1)) • A := by rw [← mul_nsmul', pow_succ']
      have hSmjX_card : (#(S + mj • X) : ℝ) ≤ Real.exp ((5 : ℝ) ^ (j + 1) * u) * (#S : ℝ) := by
        have h1 := (Nat.cast_le.mpr (card_le_card hSmjX_sub)).trans
          (card_nsmul_le_exp_mul_card hA_ne hAK (5 ^ (j + 1)))
        rw [show ((5 ^ (j + 1) : ℕ) : ℝ) * u = (5 : ℝ) ^ (j + 1) * u by push_cast; ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hAS))
          (Real.exp_pos _).le)
      obtain ⟨s, hs_lt, hs_card⟩ :=
        exists_lt_card_add_nsmul_le_rpow ⟨0, h0S⟩ ⟨0, h0X⟩ hmj1 hSmjX_card
      let S' : Finset G := S + s • X
      have hS_sub_S' : S ⊆ S' := fun z hz ↦ by simpa using add_mem_add hz (zero_mem_nsmul h0X)
      have hS'_sub : S' ⊆ (5 ^ (j + 1)) • A :=
        (add_subset_add_left (nsmul_mono_of_zero_mem h0X hs_lt.le)).trans hSmjX_sub
      have hS'X : (#(S' + X) : ℝ) ≤
          Real.exp (u ^ (1 - ((j + 1 : ℕ) : ℝ) / (t : ℝ))) * (#S' : ℝ) := by
        have hrpow : (Real.exp ((5 : ℝ) ^ (j + 1) * u)) ^ (1 / (mj : ℝ)) ≤
            Real.exp (u ^ (1 - ((j + 1 : ℕ) : ℝ) / (t : ℝ))) := by
          rw [← Real.exp_mul]; refine Real.exp_le_exp.mpr ?_
          rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hmj1)]
          have hu_eq : u ^ (1 - ((j + 1 : ℕ) : ℝ) / (t : ℝ)) *
              u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ)) = u := by
            rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
          calc (5 : ℝ) ^ (j + 1) * u
              = u ^ (1 - ((j + 1 : ℕ) : ℝ) / (t : ℝ)) *
                  ((5 : ℝ) ^ (j + 1) * u ^ (((j + 1 : ℕ) : ℝ) / (t : ℝ))) := by
                rw [← mul_left_comm, hu_eq]
            _ ≤ u ^ (1 - ((j + 1 : ℕ) : ℝ) / (t : ℝ)) * (mj : ℝ) :=
                mul_le_mul_of_nonneg_left hmj_ge (Real.rpow_nonneg hu_pos.le _)
        exact hs_card.trans (mul_le_mul_of_nonneg_right hrpow (Nat.cast_nonneg _))
      have hloss := regularization_step_loss_le hj_le hu1
      have hX_from_A :
          Real.exp (-160000 * (∑ i ∈ range (j + 1), (125 : ℝ) ^ i) * u ^ (3 + 1 / (t : ℝ))) *
            (#A : ℝ) ≤ (#X : ℝ) := by
        rw [sum_range_succ, show Real.exp (-160000 * ((∑ i ∈ range j, (125 : ℝ) ^ i) +
            (125 : ℝ) ^ j) * u ^ (3 + 1 / (t : ℝ))) =
            Real.exp (-160000 * (125 : ℝ) ^ j * u ^ (3 + 1 / (t : ℝ))) *
              Real.exp (-160000 * (∑ i ∈ range j, (125 : ℝ) ^ i) * u ^ (3 + 1 / (t : ℝ))) from by
          rw [← Real.exp_add]; congr 1; ring, mul_assoc]
        exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hT_card (by positivity)
          (Real.exp_pos _).le).trans hX_card
      exact ⟨S', X, hS_sub_S' h0S, h0X, hAS.trans hS_sub_S', hS'_sub, hS'X, hX_from_A⟩
  obtain ⟨S, T, h0S, h0T, hAS, hS_sub, hST, hT_card⟩ := hind t le_rfl
  rw [show 1 - (t : ℝ) / (t : ℝ) = 0 from by rw [div_self ht_pos.ne', sub_self], Real.rpow_zero]
    at hST
  have hgeom : ∑ i ∈ range t, (125 : ℝ) ^ i ≤ (125 : ℝ) ^ t / 124 := by
    rw [geom_sum_eq (by norm_num : (125 : ℝ) ≠ 1)]; linarith
  have hT_final :
      Real.exp (-1300 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) * (#A : ℝ) ≤ (#T : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)).trans hT_card
    have : 0 ≤ (125 : ℝ) ^ t := by positivity
    have : 0 ≤ u ^ (3 + 1 / (t : ℝ)) := Real.rpow_nonneg hu_pos.le _
    nlinarith
  exact ⟨S, T, h0S, h0T, hAS, hS_sub, hST, hT_final⟩

end MultiScaleRegularization

/-! ### Section 5: Canonical regularization parameters and Chang subgroup extraction -/

section RegularizationParameters

/-- Universal positive constant governing the Chang subgroup covering loss exponent. -/
def changSubgroupLossConst : ℝ :=
  50000000

/-- Definitional unfolding of `Finset.changSubgroupLossConst`. -/
theorem changSubgroupLossConst_def :
    changSubgroupLossConst = 50000000 :=
  rfl

/-- `Finset.changSubgroupLossConst` is strictly positive. -/
@[simp, grind .]
theorem changSubgroupLossConst_pos :
    0 < changSubgroupLossConst := by
  rw [changSubgroupLossConst_def]; norm_num

/-- Canonical hierarchy depth `t(K) = max 1 ⌊√(log log max(K, e))⌋₊` balancing the geometric
radius `5 ^ t` against the fractional exponent `1 / t` so both become sub-polynomial in
`log max(K, e)`. -/
noncomputable def regularizationDepth (K : ℝ) : ℕ :=
  max 1 ⌊Real.sqrt (Real.log (Real.log (max K (Real.exp 1))))⌋₊

/-- Definitional unfolding of `Finset.regularizationDepth`. -/
theorem regularizationDepth_def (K : ℝ) :
    regularizationDepth K = max 1 ⌊Real.sqrt (Real.log (Real.log (max K (Real.exp 1))))⌋₊ :=
  rfl

/-- The canonical regularization depth is always at least `1`. -/
theorem one_le_regularizationDepth (K : ℝ) :
    1 ≤ regularizationDepth K :=
  le_max_left 1 _

/-- Canonical sumset radius `r(K) = 5 ^ regularizationDepth K` associated with doubling `K`. -/
noncomputable def regularizationRadius (K : ℝ) : ℕ :=
  5 ^ regularizationDepth K

/-- Definitional unfolding of `Finset.regularizationRadius`. -/
theorem regularizationRadius_def (K : ℝ) :
    regularizationRadius K = 5 ^ regularizationDepth K :=
  rfl

/-- The canonical regularization radius is always at least `1`. -/
theorem one_le_regularizationRadius (K : ℝ) :
    1 ≤ regularizationRadius K :=
  Nat.one_le_pow _ 5 (by decide)

/-- Regularization loss exponent
`changSubgroupLossConst * 125 ^ t * (log max(K, e)) ^ (3 + 1 / max(t, 1))`
at hierarchy depth `t` and doubling parameter `K`. -/
noncomputable def regularizationLossExp (t : ℕ) (K : ℝ) : ℝ :=
  changSubgroupLossConst * (125 : ℝ) ^ t *
    (Real.log (max K (Real.exp 1))) ^ (3 + 1 / (max t 1 : ℝ))

/-- Definitional unfolding of `Finset.regularizationLossExp`. -/
theorem regularizationLossExp_def (t : ℕ) (K : ℝ) :
    regularizationLossExp t K =
      changSubgroupLossConst * (125 : ℝ) ^ t *
        (Real.log (max K (Real.exp 1))) ^ (3 + 1 / (max t 1 : ℝ)) :=
  rfl

/-- `Finset.regularizationLossExp t K` is strictly positive for all `t` and `K`. -/
theorem regularizationLossExp_pos (t : ℕ) (K : ℝ) :
    0 < regularizationLossExp t K := by
  rw [regularizationLossExp_def]
  have hu1 : 1 ≤ Real.log (max K (Real.exp 1)) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_max_right K _))
  exact mul_pos (mul_pos changSubgroupLossConst_pos (pow_pos (by norm_num) t))
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu1) _)

private lemma depth_pow_mul_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ,
      let t := regularizationDepth K
      let u := Real.log (max K (Real.exp 1))
      (125 : ℝ) ^ t * u ^ (1 / (t : ℝ)) ≤ C * u ^ ε := by
  let S₀ : ℝ := max (2 / ε + 1) (2 * Real.log 125 / ε)
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let T₀ : ℕ := max 1 ⌈S₀⌉₊
  let C : ℝ := (125 : ℝ) ^ T₀ * Real.exp (S₀ ^ 2)
  refine ⟨C, by positivity, fun K ↦ ?_⟩
  dsimp only
  let t : ℕ := regularizationDepth K
  let u : ℝ := Real.log (max K (Real.exp 1))
  have ht1 : 1 ≤ t := one_le_regularizationDepth K
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hu1 : 1 ≤ u :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_max_right K _))
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  let s : ℝ := Real.sqrt (Real.log u)
  have hs_sq : s ^ 2 = Real.log u := Real.sq_sqrt (Real.log_nonneg hu1)
  rcases le_or_gt S₀ s with hS₀_le | hs_lt
  · have hs_ge1 : (1 : ℝ) ≤ s :=
      (by linarith [show 0 < 2 / ε from by positivity] : (1 : ℝ) ≤ 2 / ε + 1).trans
        ((le_max_left _ _).trans hS₀_le)
    have ht_eq : t = ⌊s⌋₊ := max_eq_right (Nat.le_floor (by exact_mod_cast hs_ge1))
    have ht_le_s : (t : ℝ) ≤ s := ht_eq ▸ Nat.floor_le (Real.sqrt_nonneg _)
    have hinv_le : 1 / (t : ℝ) ≤ ε / 2 := by
      have h1 : s - 1 < (t : ℝ) := by rw [ht_eq]; linarith [Nat.lt_floor_add_one s]
      have h2ε : 2 / ε ≤ (t : ℝ) := by linarith [(le_max_left (2 / ε + 1) _).trans hS₀_le]
      rw [div_le_div_iff₀ ht_pos two_pos]; linarith [(div_le_iff₀ hε).mp h2ε]
    have h125_le : (125 : ℝ) ^ t ≤ u ^ (ε / 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 125),
        Real.rpow_def_of_pos hu_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlog125 : Real.log 125 ≤ (ε / 2) * s := by
        linarith [(div_le_iff₀ hε).mp ((le_max_right (2 / ε + 1) _).trans hS₀_le)]
      calc Real.log 125 * (t : ℝ) ≤ ((ε / 2) * s) * s :=
            mul_le_mul hlog125 ht_le_s ht_pos.le (by positivity)
        _ = Real.log u * (ε / 2) := by rw [← hs_sq]; ring
    have hC_ge1 : 1 ≤ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_exp (sq_nonneg S₀))
    calc (125 : ℝ) ^ t * u ^ (1 / (t : ℝ))
        ≤ u ^ (ε / 2) * u ^ (ε / 2) := mul_le_mul h125_le
          (Real.rpow_le_rpow_of_exponent_le hu1 hinv_le) (Real.rpow_nonneg hu_pos.le _)
          (by positivity)
      _ = u ^ ε := by rw [← Real.rpow_add hu_pos, add_halves]
      _ ≤ C * u ^ ε := le_mul_of_one_le_left (Real.rpow_nonneg hu_pos.le _) hC_ge1
  · have ht_le_T₀ : t ≤ T₀ := max_le (le_max_left 1 _) ((by
      exact_mod_cast (Nat.floor_le (Real.sqrt_nonneg _)).trans
        (hs_lt.le.trans (Nat.le_ceil S₀)) : ⌊s⌋₊ ≤ ⌈S₀⌉₊).trans (le_max_right 1 _))
    have hu_le : u ≤ Real.exp (S₀ ^ 2) := by
      rw [← Real.exp_log hu_pos, ← hs_sq]
      exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_lt.le 2)
    have hu_inv : u ^ (1 / (t : ℝ)) ≤ u := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1
        (div_le_one_of_le₀ (by exact_mod_cast ht1) ht_pos.le)
    calc (125 : ℝ) ^ t * u ^ (1 / (t : ℝ))
        ≤ (125 : ℝ) ^ T₀ * Real.exp (S₀ ^ 2) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) ht_le_T₀) (hu_inv.trans hu_le)
            (Real.rpow_nonneg hu_pos.le _) (by positivity)
      _ ≤ C * u ^ ε := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hu1 hε.le)

/-- Sub-polynomial asymptotic bound for `Finset.regularizationLossExp` at canonical depth:
for every `ε > 0`, there exists `C > 0` such that for all `K ∈ ℝ`,
`regularizationLossExp (regularizationDepth K) K ≤ C * (log max(K, e)) ^ (3 + ε)`. -/
theorem exists_regularizationLossExp_le_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ,
      regularizationLossExp (regularizationDepth K) K ≤
        C * (Real.log (max K (Real.exp 1))) ^ (3 + ε) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := depth_pow_mul_rpow_le hε
  refine ⟨changSubgroupLossConst * C₀, mul_pos changSubgroupLossConst_pos hC₀_pos, fun K ↦ ?_⟩
  let t := regularizationDepth K
  let u := Real.log (max K (Real.exp 1))
  have hu_pos : 0 < u := zero_lt_one.trans_le
    ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_max_right K _)))
  have hmax : (max t 1 : ℝ) = (t : ℝ) := by
    exact_mod_cast max_eq_left (one_le_regularizationDepth K)
  rw [regularizationLossExp_def]
  change changSubgroupLossConst * (125 : ℝ) ^ t * u ^ (3 + 1 / (max t 1 : ℝ)) ≤
    changSubgroupLossConst * C₀ * u ^ (3 + ε)
  rw [hmax, Real.rpow_add hu_pos, Real.rpow_add hu_pos]
  calc changSubgroupLossConst * (125 : ℝ) ^ t * (u ^ (3 : ℝ) * u ^ (1 / (t : ℝ)))
      = changSubgroupLossConst * u ^ (3 : ℝ) * ((125 : ℝ) ^ t * u ^ (1 / (t : ℝ))) := by ring
    _ ≤ changSubgroupLossConst * u ^ (3 : ℝ) * (C₀ * u ^ ε) :=
        mul_le_mul_of_nonneg_left (hC₀ K)
          (mul_nonneg changSubgroupLossConst_pos.le (Real.rpow_nonneg hu_pos.le _))
    _ = changSubgroupLossConst * C₀ * (u ^ (3 : ℝ) * u ^ ε) := by ring

/-- Sub-polynomial asymptotic bound for `Finset.regularizationRadius`:
for every `ε > 0`, there exists `C > 0` such that for all `K ∈ ℝ`,
`(regularizationRadius K : ℝ) ≤ C * (log max(K, e)) ^ ε`. -/
theorem exists_regularizationRadius_le_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ,
      (regularizationRadius K : ℝ) ≤ C * (Real.log (max K (Real.exp 1))) ^ ε := by
  obtain ⟨C, hC_pos, hC⟩ := depth_pow_mul_rpow_le hε
  refine ⟨C, hC_pos, fun K ↦ ?_⟩
  let t := regularizationDepth K
  let u := Real.log (max K (Real.exp 1))
  have hu1 : 1 ≤ u :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_max_right K _))
  rw [regularizationRadius_def, Nat.cast_pow, Nat.cast_ofNat]
  calc (5 : ℝ) ^ t
      ≤ (125 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
    _ ≤ (125 : ℝ) ^ t * u ^ (1 / (t : ℝ)) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hu1 (by positivity))
    _ ≤ C * u ^ ε := hC K

/-- **Regularized Chang subgroup covering in finite exponent-$2$ abelian groups**:
given `0 ∈ A` with `|A + A| ≤ K |A|` and hierarchy depth `t ≥ 1`, there exist a finite subset `X`
(`0 ∈ X`), integers `m ≥ 5 ^ t * log max(K, e)` and `k ≤ changSubgroupLossConst * 125 ^ t *
(log max(K, e)) ^ (3 + 1 / t)`, and a finite additive subgroup `U` with carrier `U_fin` such that
`m • X ⊆ (8 * 5 ^ t) • A`, `X ⊆ U_fin`, `2 ^ (-k) * |U_fin| < |X|`, and
`|U_fin| ≥ exp(-changSubgroupLossConst * 125 ^ t * (log max(K, e)) ^ (3 + 1 / t)) * |A|`. -/
theorem exists_addSubgroup_chang_covering_of_card_add_le
    {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (hG : ∀ y : G, 2 • y = 0) {A : Finset G} (h0A : (0 : G) ∈ A)
    {K : ℝ} (hAK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) {t : ℕ} (ht : 1 ≤ t) :
    ∃ (X : Finset G) (m k : ℕ) (U : AddSubgroup G) (U_fin : Finset G),
      (0 : G) ∈ X ∧
      1 ≤ m ∧
      (5 : ℝ) ^ t * Real.log (max K (Real.exp 1)) ≤ (m : ℝ) ∧
      m • X ⊆ (8 * 5 ^ t) • A ∧
      (k : ℝ) ≤ changSubgroupLossConst * (125 : ℝ) ^ t *
        (Real.log (max K (Real.exp 1))) ^ (3 + 1 / (t : ℝ)) ∧
      (U : Set G) = (U_fin : Set G) ∧
      X ⊆ U_fin ∧
      (2 : ℝ) ^ (-(k : ℝ)) * (#U_fin : ℝ) < (#X : ℝ) ∧
      Real.exp (-changSubgroupLossConst * (125 : ℝ) ^ t *
        (Real.log (max K (Real.exp 1))) ^ (3 + 1 / (t : ℝ))) * (#A : ℝ) ≤ (#U_fin : ℝ) := by
  let u : ℝ := Real.log (max K (Real.exp 1))
  have hu1 : 1 ≤ u :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_max_right K _))
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have h5t_u : (1 : ℝ) ≤ (5 : ℝ) ^ t * u :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hu1
  have h25t_u : (1 : ℝ) ≤ (25 : ℝ) ^ t * u ^ (2 + 1 / (t : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow hu1 (by positivity))
  have h125t_u : (1 : ℝ) ≤ (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow hu1 (by positivity))
  -- Step 1: Multi-scale relative-doubling regularization
  obtain ⟨S, T, h0S, h0T, hAS, hS_sub, hST, hT_card⟩ :=
    exists_relative_doubling_regularization_of_card_add_le hG h0A hAK ht
  -- Step 2: Final Croot--Sisask step at `m = ⌈30 * 5^t * u⌉₊`
  let m : ℕ := ⌈30 * (5 : ℝ) ^ t * u⌉₊
  have hm_ge30 : 30 * (5 : ℝ) ^ t * u ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ge : (5 : ℝ) ^ t * u ≤ (m : ℝ) := by linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (h5t_u.trans hm_ge)
  have hm_le : (m : ℝ) ≤ 31 * (5 : ℝ) ^ t * u := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 30 * (5 : ℝ) ^ t * u)).le
    dsimp [m]; linarith
  let M : ℝ := Real.exp (2 * (5 : ℝ) ^ t * u)
  have h2S : (#(2 • S) : ℝ) ≤ M * (#S : ℝ) := by
    simpa [M, Nat.cast_pow] using card_two_nsmul_le_exp_of_subset ⟨0, h0A⟩ hAK hAS hS_sub
  obtain ⟨X, h0X, hmX_4S, hX_from_T⟩ :=
    exists_crootSisask_almostPeriod_of_card_add_le hG h0S h0T
      (Real.one_le_exp zero_le_one) (Real.one_le_exp (by positivity)) hST h2S hm1
  have hmX_sub : m • X ⊆ (8 * 5 ^ t) • A := by
    calc m • X ⊆ 4 • S := hmX_4S
      _ ⊆ 4 • ((5 ^ t) • A) := nsmul_subset_nsmul_left hS_sub
      _ = (4 * 5 ^ t) • A := (mul_nsmul' A 4 (5 ^ t)).symm
      _ ⊆ (8 * 5 ^ t) • A := nsmul_mono_of_zero_mem h0A (by omega)
  have hX_from_A :
      Real.exp (-1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) * (#A : ℝ) ≤ (#X : ℝ) := by
    have hlogM : Real.log M = 2 * (5 : ℝ) ^ t * u := Real.log_exp _
    have hp_le : ((max 1 ⌈Real.log M⌉₊ : ℕ) : ℝ) ≤ 3 * (5 : ℝ) ^ t * u := by
      have hceil : (⌈Real.log M⌉₊ : ℝ) ≤ 2 * (5 : ℝ) ^ t * u + 1 := by
        rw [hlogM]; exact (Nat.ceil_lt_add_one (by positivity)).le
      rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
    have h125_eq : (5 : ℝ) ^ t * ((5 : ℝ) ^ t) ^ 2 = (125 : ℝ) ^ t := by
      rw [← pow_succ', ← pow_mul, mul_comm t 3, pow_mul]; norm_num
    have hu3_le : u ^ 3 ≤ u ^ (3 + 1 / (t : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1
        (by push_cast; linarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity])
    have hd_le :
        ((512 * max 1 ⌈Real.log M⌉₊ * m ^ 2 : ℕ) : ℝ) * Real.log (Real.exp 1) + 1 ≤
          1498700 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) := by
      rw [Real.log_exp 1, mul_one]
      have h1 : ((512 * max 1 ⌈Real.log M⌉₊ * m ^ 2 : ℕ) : ℝ) ≤
          1476096 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) := by
        calc ((512 * max 1 ⌈Real.log M⌉₊ * m ^ 2 : ℕ) : ℝ)
            = 512 * ((max 1 ⌈Real.log M⌉₊ : ℕ) : ℝ) * (m : ℝ) ^ 2 := by push_cast; ring
          _ ≤ 512 * (3 * (5 : ℝ) ^ t * u) * (31 * (5 : ℝ) ^ t * u) ^ 2 := by gcongr
          _ = 1476096 * ((5 : ℝ) ^ t * ((5 : ℝ) ^ t) ^ 2) * u ^ 3 := by ring
          _ = 1476096 * (125 : ℝ) ^ t * u ^ 3 := by rw [h125_eq]
          _ ≤ 1476096 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) := by gcongr
      linarith
    rw [show Real.exp (-1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) =
        Real.exp (-1498700 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) *
          Real.exp (-1300 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) from by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc]
    exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hT_card (by positivity)
      (Real.exp_pos _).le).trans hX_from_T
  -- Step 3: Plünnecke--Ruzsa and Chang's covering lemma
  let l : ℕ := ⌈1500001 * (25 : ℝ) ^ t * u ^ (2 + 1 / (t : ℝ))⌉₊
  have hl_ge : 1500001 * (25 : ℝ) ^ t * u ^ (2 + 1 / (t : ℝ)) ≤ (l : ℝ) := Nat.le_ceil _
  have hl_le : (l : ℝ) ≤ 1500002 * (25 : ℝ) ^ t * u ^ (2 + 1 / (t : ℝ)) := by
    have := (Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ 1500001 * (25 : ℝ) ^ t * u ^ (2 + 1 / (t : ℝ)))).le
    dsimp [l]; linarith
  have hl1 : 1 ≤ l := by exact_mod_cast (h25t_u.trans (by linarith : _ ≤ (l : ℝ)))
  let k : ℕ := (m * l) / 4
  have h3k1_le : 3 * k + 1 ≤ m * l := by
    have hm30 : 30 ≤ m := by exact_mod_cast (show (30 : ℝ) ≤ (m : ℝ) by linarith)
    have : 4 ≤ m * l := by nlinarith
    omega
  have h5_25 : (5 : ℝ) ^ t * (25 : ℝ) ^ t = (125 : ℝ) ^ t := by rw [← mul_pow]; norm_num
  have hu_23 : u * u ^ (2 + 1 / (t : ℝ)) = u ^ (3 + 1 / (t : ℝ)) := by
    rw [← Real.rpow_one_add' hu_pos.le (by positivity)]; congr 1; ring
  have hk_le : (k : ℝ) ≤ changSubgroupLossConst * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) := by
    have hk_ml : (k : ℝ) ≤ (m : ℝ) * (l : ℝ) / 4 := by
      have : 4 * (k : ℝ) ≤ (m : ℝ) * (l : ℝ) := by exact_mod_cast Nat.mul_div_le (m * l) 4
      linarith
    rw [changSubgroupLossConst_def]
    calc (k : ℝ)
        ≤ (31 * (5 : ℝ) ^ t * u) *
            (1500002 * (25 : ℝ) ^ t * u ^ (2 + 1 / (t : ℝ))) / 4 :=
          hk_ml.trans (by gcongr)
      _ = (31 * 1500002 / 4 : ℝ) * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) := by
          rw [← h5_25, ← hu_23]; ring
      _ ≤ 50000000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) := by nlinarith
  have hcard_3k1 : (#((3 * k + 1) • X) : ℝ) < (2 : ℝ) ^ (k : ℝ) * (#X : ℝ) := by
    have hsub : (3 * k + 1) • X ⊆ (4 * l * 5 ^ t) • A := by
      calc (3 * k + 1) • X ⊆ (m * l) • X := nsmul_mono_of_zero_mem h0X h3k1_le
        _ = l • (m • X) := by rw [mul_comm, mul_nsmul']
        _ ⊆ l • (4 • ((5 ^ t) • A)) :=
            nsmul_subset_nsmul_left (hmX_4S.trans (nsmul_subset_nsmul_left hS_sub))
        _ = (4 * l * 5 ^ t) • A := by rw [← mul_nsmul', ← mul_nsmul']; ring_nf
    have hpr := (Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_nsmul_le_exp_mul_card ⟨0, h0A⟩ hAK (4 * l * 5 ^ t))
    rw [show ((4 * l * 5 ^ t : ℕ) : ℝ) * u = 4 * (l : ℝ) * (5 : ℝ) ^ t * u by push_cast; ring]
      at hpr
    have hX_ne : X.Nonempty := ⟨0, h0X⟩
    have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
    have hA_le_X : (#A : ℝ) ≤ Real.exp (1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) *
        (#X : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hX_from_A
        (Real.exp_pos (1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)))).le
      rw [← mul_assoc, ← Real.exp_add, show 1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) +
          -1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) = 0 by ring, Real.exp_zero, one_mul]
        at hm
      exact hm
    have hexp_lt :
        4 * (l : ℝ) * (5 : ℝ) ^ t * u + 1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) <
          (k : ℝ) * Real.log 2 := by
      have hk_ge : (m * l : ℝ) / 4 - 1 ≤ (k : ℝ) := by
        have : (m * l : ℝ) ≤ 4 * (k : ℝ) + 3 := by exact_mod_cast (by omega : m * l ≤ 4 * k + 3)
        linarith
      have hml_lb : 30 * (l : ℝ) * (5 : ℝ) ^ t * u ≤ (m : ℝ) * (l : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hm_ge30 (Nat.cast_nonneg l)]
      have h5lu :
          1500001 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) ≤ (l : ℝ) * (5 : ℝ) ^ t * u := by
        calc _ = (1500001 * (25 : ℝ) ^ t * u ^ (2 + 1 / (t : ℝ))) * ((5 : ℝ) ^ t * u) := by
              rw [← h5_25, ← hu_23]; ring
          _ ≤ (l : ℝ) * ((5 : ℝ) ^ t * u) := mul_le_mul_of_nonneg_right hl_ge (by positivity)
          _ = _ := by ring
      have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hk_log2 : (2 / 3 : ℝ) * ((m : ℝ) * (l : ℝ) / 4 - 1) ≤ (k : ℝ) * Real.log 2 :=
        (mul_le_mul_of_nonneg_left hk_ge (by norm_num)).trans
          ((mul_le_mul_of_nonneg_right hlog2.le (Nat.cast_nonneg k)).trans_eq (mul_comm _ _))
      linarith
    calc (#((3 * k + 1) • X) : ℝ)
        ≤ Real.exp (4 * (l : ℝ) * (5 : ℝ) ^ t * u +
            1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) * (#X : ℝ) :=
          hpr.trans ((mul_le_mul_of_nonneg_left hA_le_X (Real.exp_pos _).le).trans_eq
            (by rw [← mul_assoc, ← Real.exp_add]))
      _ < Real.exp ((k : ℝ) * Real.log 2) * (#X : ℝ) :=
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hexp_lt) hX_pos
      _ = (2 : ℝ) ^ (k : ℝ) * (#X : ℝ) := by
          rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
  obtain ⟨U, U_fin, hU_coe, hX_U, _, hU_dens⟩ :=
    exists_addSubgroup_of_card_nsmul_lt_two_pow hG h0X hcard_3k1
  have hA_le_U :
      Real.exp (-changSubgroupLossConst * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) * (#A : ℝ) ≤
        (#U_fin : ℝ) := by
    have hexp : Real.exp (-changSubgroupLossConst * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) ≤
        Real.exp (-1500000 * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) := by
      rw [changSubgroupLossConst_def]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact ((mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)).trans hX_from_A).trans
      (Nat.cast_le.mpr (card_le_card hX_U))
  exact ⟨X, m, k, U, U_fin, h0X, hm1, hm_ge, hmX_sub, hk_le, hU_coe, hX_U, hU_dens, hA_le_U⟩

/-- Concrete non-vacuity witness on the nontrivial exponent-$2$ group `Fin 2 → ZMod 2`:
for `A = {0, (1, 0)}` (doubling constant `K = 1`) and `t = 1`, all hypotheses of
`Finset.exists_addSubgroup_chang_covering_of_card_add_le` hold, yielding a nonempty Chang subgroup
and illustrating non-vacuity of the regularization pipeline. -/
theorem exists_chang_covering_witness_zmod2 :
    let G := Fin 2 → ZMod 2
    let e₀ : G := ![1, 0]
    let A : Finset G := {0, e₀}
    (∀ y : G, 2 • y = 0) ∧
    (0 : G) ∈ A ∧
    (#(A + A) : ℝ) ≤ 1 * (#A : ℝ) ∧
    ∃ (X : Finset G) (m k : ℕ) (U : AddSubgroup G) (U_fin : Finset G),
      (0 : G) ∈ X ∧ 1 ≤ m ∧ m • X ⊆ (8 * 5 ^ 1) • A ∧
      (U : Set G) = (U_fin : Set G) ∧ X ⊆ U_fin ∧
      (2 : ℝ) ^ (-(k : ℝ)) * (#U_fin : ℝ) < (#X : ℝ) := by
  intro G e₀ A
  have hG : ∀ y : G, 2 • y = 0 := fun y ↦ by
    ext i; fin_cases i <;> (change (2 : ℕ) • (y _) = 0; generalize y _ = z; fin_cases z <;> decide)
  have h0A : (0 : G) ∈ A := mem_insert_self 0 {e₀}
  have hAA : A + A = A := by
    ext z; simp only [A, mem_add, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩
      · left; simp
      · right; simp
      · right; simp
      · left; exact add_self_eq_zero_of_two_nsmul hG e₀
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, add_zero 0⟩
      · exact ⟨0, Or.inl rfl, e₀, Or.inr rfl, zero_add e₀⟩
  have hAK : (#(A + A) : ℝ) ≤ 1 * (#A : ℝ) := by rw [hAA, one_mul]
  obtain ⟨X, m, k, U, U_fin, h0X, hm1, _, hmX, _, hU_coe, hX_U, hU_dens, _⟩ :=
    exists_addSubgroup_chang_covering_of_card_add_le hG h0A hAK le_rfl
  exact ⟨hG, h0A, hAK, X, m, k, U, U_fin, h0X, hm1, hmX, hU_coe, hX_U, hU_dens⟩

end RegularizationParameters

end Finset
