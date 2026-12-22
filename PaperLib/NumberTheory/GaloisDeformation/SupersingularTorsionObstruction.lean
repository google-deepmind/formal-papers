module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

import PaperLib.NumberTheory.GaloisDeformation.PotentialGoodInertia
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.KerReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.Uniformizer

/-!
# Supersingular Torsion Obstruction and Formal-Group Multiplication Series

This module establishes the formal-group `[p]`-series root parametrization of `p`-torsion points in
the kernel of reduction over a characteristic-zero nonarchimedean local field, records the
Weierstrass-degree coefficient properties of `[p](T)` from the formal-group height, and proves
Serre's supersingular torsion obstruction: over a characteristic-zero nonarchimedean local field
`K` of residue characteristic `p` in which `p` is a uniformizer, an elliptic curve with good
supersingular reduction admits no nontrivial proper `Gal(K̄/K)`-invariant `p`-torsion subgroup.
All proofs use only standard Lean axioms.

## Main results

- `PaperLib.NumberTheory.card_roots_powerSeries_le`: Weierstrass-degree bound on the number of
  roots of a convergent power series in the open unit disk of a complete ultrametric field.
- `PaperLib.NumberTheory.exists_formalGroup_nsmulSeries_root_of_kerReduction`: embeds the
  `p`-torsion points in the kernel of reduction of an integral elliptic curve over a local field
  into the open unit disk as roots of the formal-group `[p]`-series.
- `PaperLib.NumberTheory.coeff_nsmulSeries_of_formalGroup_height`: extracts the Weierstrass
  coefficient properties of `[p](T)` from the height of the reduced formal group.
- `PaperLib.NumberTheory.not_isSupersingular_of_galoisInvariant_torsionSubgroup`: rules out good
  supersingular reduction whenever `W(K̄)[p]` contains a nontrivial proper `Gal(K̄/K)`-invariant
  subgroup and `p` is a uniformizer of `K`.

## References

- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331, §1.11. DOI: `10.1007/bf01405086`.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009),
  Chapters IV and VII. DOI: `10.1007/978-0-387-09494-6`.
-/

public section

universe u

namespace PaperLib.NumberTheory

/-! ### Section 1: Ultrametric power-series, valuation, and point-cast helpers -/

private lemma natCard_addSubgroup_eq_prime
    {V : Type*} [AddCommGroup V] {p : ℕ} (hp : p.Prime)
    (hcardV : Nat.card V = p ^ 2) (H : AddSubgroup V) (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤) :
    Nat.card H = p := by
  have _ : Finite V :=
    Nat.finite_of_card_ne_zero (by rw [hcardV]; exact pow_ne_zero 2 hp.ne_zero)
  have hdvd : Nat.card H ∣ p ^ 2 := by
    rw [← hcardV, ← Nat.card_congr (AddSubgroup.topEquiv (G := V)).toEquiv]
    exact AddSubgroup.card_dvd_of_le (le_top : H ≤ ⊤)
  have hne1 : Nat.card H ≠ 1 := fun h1 ↦ hH_bot (eq_bot_iff.mpr fun x hx ↦ by
    have _ : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 0))
  have hne_sq : Nat.card H ≠ p ^ 2 := fun hsq ↦ hH_top (eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨⟨y, hy⟩, hyx⟩ :=
      (Subtype.val_injective.bijective_of_nat_card_le (by rw [hsq, hcardV])).2 x
    exact hyx ▸ hy)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  interval_cases k
  · simp only [pow_zero] at hk_eq; exact absurd hk_eq hne1
  · simpa using hk_eq
  · exact absurd hk_eq hne_sq

private lemma norm_tsum_le_of_forall_norm_le
    {F : Type*} [NormedField F] [IsUltrametricDist F]
    {f : ℕ → F} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ n, ‖f n‖ ≤ r) :
    ‖∑' n : ℕ, f n‖ ≤ r := by
  classical
  by_cases hsum : Summable f
  · refine (isClosed_le continuous_norm continuous_const).mem_of_tendsto hsum.hasSum
      (Filter.Eventually.of_forall fun s ↦ ?_)
    induction s using Finset.induction_on with
    | empty => simpa using hr
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf a) ih)
  · rw [tsum_eq_zero_of_not_summable hsum, norm_zero]; exact hr

private lemma tsum_ne_zero_of_unique_dominant
    {F : Type*} [NormedField F] [IsUltrametricDist F]
    {f : ℕ → F} (hsum : Summable f) (m : ℕ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r < ‖f m‖) (hrest : ∀ n ≠ m, ‖f n‖ ≤ r) :
    (∑' n : ℕ, f n) ≠ 0 := by
  have hsplit : ∑' n : ℕ, f n = f m + ∑' n : ℕ, (if n = m then 0 else f n) := by
    simpa [eq_comm] using hsum.tsum_eq_add_tsum_ite m
  have htail : ‖∑' n : ℕ, (if n = m then 0 else f n)‖ ≤ r :=
    norm_tsum_le_of_forall_norm_le hr0 fun n ↦ by split_ifs with h; exacts [by simpa, hrest n h]
  intro hzero; rw [hsplit, add_eq_zero_iff_eq_neg] at hzero
  have hnorm : ‖f m‖ = ‖∑' n : ℕ, (if n = m then 0 else f n)‖ := by rw [hzero, norm_neg]
  linarith

private lemma summable_of_norm_le_geom
    {F : Type*} [NormedField F] [CompleteSpace F]
    {c : ℕ → F} (hc : ∀ n, ‖c n‖ ≤ 1) {z : F} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ c n * z ^ n :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (hc n)

/-- **Ultrametric Weierstrass root bound**: a power series `∑ cₙ zⁿ` over a complete ultrametric
normed field with `‖cₙ‖ ≤ 1` for all `n`, `‖cₙ‖ < 1` for `n < d`, and `‖c_d‖ = 1` has at most `d`
roots in the open unit disk `{z | ‖z‖ < 1}`. -/
theorem card_roots_powerSeries_le
    {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] :
    ∀ (d : ℕ) (c : ℕ → F), (∀ n, ‖c n‖ ≤ 1) → (∀ n < d, ‖c n‖ < 1) → ‖c d‖ = 1 →
      ∀ (S : Finset F), (∀ z ∈ S, ‖z‖ < 1) →
        (∀ z ∈ S, (∑' n : ℕ, c n * z ^ n) = 0) → S.card ≤ d
  | 0, c, hc_le, _, hc0, S, hS_lt, hS_root => by
    by_contra hpos
    obtain ⟨z, hzS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hz := hS_lt z hzS
    refine tsum_ne_zero_of_unique_dominant (summable_of_norm_le_geom hc_le hz) 0 ‖z‖
      (norm_nonneg z) (by simpa [hc0] using hz) (fun n hn ↦ ?_) (hS_root z hzS)
    rw [norm_mul, norm_pow]; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; rw [pow_succ']
    exact (mul_le_of_le_one_left
      (mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg z) k)) (hc_le _)).trans
      (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz.le))
  | d + 1, c, hc_le, hc_lt, hc_eq, S, hS_lt, hS_root => by
    classical
    by_cases hS : S.Nonempty
    · obtain ⟨z₀, hz₀S⟩ := hS; have hz₀ := hS_lt z₀ hz₀S
      let b : ℕ → F := fun k ↦ ∑' j : ℕ, c (k + 1 + j) * z₀ ^ j
      have hb_sum : ∀ k, Summable fun j : ℕ ↦ c (k + 1 + j) * z₀ ^ j := fun k ↦
        summable_of_norm_le_geom (fun j ↦ hc_le (k + 1 + j)) hz₀
      have hb_le : ∀ k, ‖b k‖ ≤ 1 := fun k ↦ norm_tsum_le_of_forall_norm_le zero_le_one fun j ↦ by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z₀) j) (hc_le _)).trans
          (pow_le_one₀ (norm_nonneg z₀) hz₀.le)
      have hb_rec : ∀ k, b k = c (k + 1) + z₀ * b (k + 1) := fun k ↦ by
        dsimp only [b]; rw [(hb_sum k).tsum_eq_zero_add]
        simp only [add_zero, pow_zero, mul_one, ← tsum_mul_left]
        congr 1; refine tsum_congr fun j ↦ ?_
        rw [show k + 1 + (j + 1) = k + 1 + 1 + j by omega, pow_succ']; ring
      have hb_lt : ∀ k < d, ‖b k‖ < 1 := fun k hk ↦ by
        rw [hb_rec k]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hc_lt (k + 1) (by omega))
          (by rw [norm_mul]
              exact (mul_le_of_le_one_right (norm_nonneg z₀) (hb_le _)).trans_lt hz₀))
      have hb_eq : ‖b d‖ = 1 := by
        rw [hb_rec d]
        have hlt : ‖z₀ * b (d + 1)‖ < ‖c (d + 1)‖ := by
          rw [hc_eq, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg z₀) (hb_le (d + 1))).trans_lt hz₀
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hc_eq]
      have hz₀_b0 : -(z₀ * b 0) = c 0 := by
        have hz₀_root := hS_root z₀ hz₀S
        rw [(summable_of_norm_le_geom hc_le hz₀).tsum_eq_zero_add] at hz₀_root
        simp only [pow_zero, mul_one] at hz₀_root
        have htail : z₀ * b 0 = ∑' j : ℕ, c (j + 1) * z₀ ^ (j + 1) := by
          dsimp only [b]; rw [← tsum_mul_left]
          refine tsum_congr fun j ↦ ?_; rw [show 0 + 1 + j = j + 1 by omega, pow_succ']; ring
        rw [← htail] at hz₀_root; exact eq_of_sub_eq_zero (by linear_combination -hz₀_root)
      have hS'_root : ∀ z ∈ S.erase z₀, (∑' k : ℕ, b k * z ^ k) = 0 := fun z hz' ↦ by
        have hz_ne := (Finset.mem_erase.mp hz').1; have hzS := (Finset.mem_erase.mp hz').2
        have hz := hS_lt z hzS; have hsum_b := summable_of_norm_le_geom hb_le hz
        have hmul_eq : (z - z₀) * (∑' k : ℕ, b k * z ^ k) = ∑' n : ℕ, c n * z ^ n := by
          rw [sub_mul, ← tsum_mul_left, ← tsum_mul_left]
          have h1 := hsum_b.mul_left z; have h2 := hsum_b.mul_left z₀
          have h2' : Summable fun k : ℕ ↦ z₀ * (b (k + 1) * z ^ (k + 1)) :=
            (summable_nat_add_iff 1).mpr h2
          have hsplit2 : (∑' k : ℕ, z₀ * (b k * z ^ k)) =
              z₀ * b 0 + ∑' k : ℕ, z₀ * (b (k + 1) * z ^ (k + 1)) := by
            simpa only [pow_zero, mul_one] using h2.tsum_eq_zero_add
          have hsub : (∑' k : ℕ, z * (b k * z ^ k)) -
              (∑' k : ℕ, z₀ * (b (k + 1) * z ^ (k + 1))) =
              ∑' k : ℕ, c (k + 1) * z ^ (k + 1) := by
            rw [← h1.tsum_sub h2']; refine tsum_congr fun k ↦ ?_
            have hrec := hb_rec k; rw [pow_succ']; linear_combination (z * z ^ k) * hrec
          rw [hsplit2, (summable_of_norm_le_geom hc_le hz).tsum_eq_zero_add]
          simp only [pow_zero, mul_one]; linear_combination hsub + hz₀_b0
        rw [hS_root z hzS] at hmul_eq
        exact (mul_eq_zero.mp hmul_eq).resolve_left (sub_ne_zero.mpr hz_ne)
      have hcard' := card_roots_powerSeries_le d b hb_le hb_lt hb_eq (S.erase z₀)
        (fun z hz ↦ hS_lt z (Finset.mem_of_mem_erase hz)) hS'_root
      have := Finset.card_erase_add_one hz₀S; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _

private lemma norm_eq_pow_of_height_two_root
    {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {p : ℕ} (hp : p.Prime) {c : ℕ → F} {z : F}
    (hc0 : c 0 = 0) (hc1 : c 1 = (p : F))
    (hc_le_one : ∀ n, ‖c n‖ ≤ 1) (hc_le_p : ∀ n < p ^ 2, ‖c n‖ ≤ ‖(p : F)‖)
    (hc_psq : ‖c (p ^ 2)‖ = 1) (hz_ne : z ≠ 0) (hz_lt : ‖z‖ < 1)
    (hroot : (∑' n : ℕ, c n * z ^ n) = 0) :
    ‖(p : F)‖ = ‖z‖ ^ (p ^ 2 - 1) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hsum := summable_of_norm_le_geom hc_le_one hz_lt
  have hnorm_eq : ‖(p : F)‖ * ‖z‖ = ‖z‖ ^ (p ^ 2) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set r : ℝ := max (‖(p : F)‖ * ‖z‖) (‖z‖ ^ (p ^ 2 + 1))
      refine tsum_ne_zero_of_unique_dominant hsum (p ^ 2) r
        (le_max_of_le_left (mul_nonneg (norm_nonneg _) hz_pos.le))
        (by rw [norm_mul, hc_psq, one_mul, norm_pow]
            exact max_lt hlt (by
              rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hz_pos _) hz_lt))
        (fun n hn ↦ ?_) hroot
      by_cases hn0 : n = 0
      · rw [hn0, hc0, zero_mul, norm_zero]
        exact le_max_of_le_left (mul_nonneg (norm_nonneg _) hz_pos.le)
      · by_cases hn_lt : n < p ^ 2
        · refine le_trans ?_ (le_max_left _ _); rw [norm_mul, norm_pow]
          have hpow : ‖z‖ ^ n ≤ ‖z‖ := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
            rw [pow_succ']; exact mul_le_of_le_one_right hz_pos.le (pow_le_one₀ hz_pos.le hz_lt.le)
          exact mul_le_mul (hc_le_p n hn_lt) hpow (pow_nonneg hz_pos.le _) (norm_nonneg _)
        · refine le_trans ?_ (le_max_right _ _); rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (pow_nonneg hz_pos.le _) (hc_le_one n)).trans
            (pow_le_pow_of_le_one hz_pos.le hz_lt.le (by omega : p ^ 2 + 1 ≤ n))
    · set r : ℝ := max (‖z‖ ^ (p ^ 2)) (‖(p : F)‖ * ‖z‖ ^ 2)
      refine tsum_ne_zero_of_unique_dominant hsum 1 r
        (le_max_of_le_left (pow_nonneg hz_pos.le _))
        (by rw [hc1, pow_one, norm_mul]
            exact max_lt hgt (by
              have hp_pos : 0 < ‖(p : F)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
              calc ‖(p : F)‖ * ‖z‖ ^ 2 = (‖(p : F)‖ * ‖z‖) * ‖z‖ := by ring
                _ < ‖(p : F)‖ * ‖z‖ := mul_lt_of_lt_one_right (mul_pos hp_pos hz_pos) hz_lt))
        (fun n hn ↦ ?_) hroot
      by_cases hn0 : n = 0
      · rw [hn0, hc0, zero_mul, norm_zero]; exact le_max_of_le_left (pow_nonneg hz_pos.le _)
      · by_cases hn_lt : n < p ^ 2
        · refine le_trans ?_ (le_max_right _ _); rw [norm_mul, norm_pow]
          exact mul_le_mul (hc_le_p n hn_lt)
            (pow_le_pow_of_le_one hz_pos.le hz_lt.le (by omega : 2 ≤ n))
            (pow_nonneg hz_pos.le _) (norm_nonneg _)
        · refine le_trans ?_ (le_max_left _ _); rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (pow_nonneg hz_pos.le _) (hc_le_one n)).trans
            (pow_le_pow_of_le_one hz_pos.le hz_lt.le (by omega : p ^ 2 ≤ n))
  have hpsq : p ^ 2 = (p ^ 2 - 1) + 1 := (Nat.sub_add_cancel (by nlinarith [hp.two_le])).symm
  rw [hpsq, pow_succ] at hnorm_eq; exact mul_right_cancel₀ hz_pos.ne' hnorm_eq

private lemma continuous_ringHom_of_pow_bound
    {A F : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [NormedField F] [IsUltrametricDist F] {I : Ideal A} [Fact (IsAdic I)]
    (φ : A →+* F) {π : ℝ} (hπ0 : 0 ≤ π) (hπ_lt : π < 1)
    (h0 : ∀ x : A, ‖φ x‖ ≤ 1) (h1 : ∀ x ∈ I, ‖φ x‖ ≤ π) :
    Continuous φ := by
  have hpow : ∀ (k : ℕ) (x : A), x ∈ I ^ k → ‖φ x‖ ≤ π ^ k := fun k ↦ by
    induction k with
    | zero => intro x _; simpa using h0 x
    | succ k ih =>
      intro x hx; rw [pow_succ'] at hx ⊢
      refine Submodule.mul_induction_on hx
        (fun a ha b hb ↦ by
          rw [map_mul, norm_mul]
          exact mul_le_mul (h1 a ha) (ih b hb) (norm_nonneg _) hπ0)
        (fun a b ha hb ↦ by
          rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb))
  refine continuous_of_continuousAt_zero φ.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε; obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hπ_lt
  have hadic : IsAdic I := Fact.out
  rw [Filter.Eventually, hadic.hasBasis_nhds_zero.mem_iff]
  exact ⟨k, trivial, fun x hx ↦ by
    change dist (φ x) 0 < ε; rw [dist_zero_right]; exact (hpow k x hx).trans_lt hk⟩

private lemma residue_card_gt_one {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] :
    (1 : ℝ) < (Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) : ℝ) := by
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer)
  rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card

private lemma one_le_toAdd_of_abs_lt_one {L : Type u} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {x : L} (hx : x ≠ 0)
    (hlt : TauCeti.normalizedAbsoluteValue L x < 1) :
    (1 : ℤ) ≤ Multiplicative.toAdd (TauCeti.normalizedValuation L (Units.mk0 x hx)) := by
  have hltR : (TauCeti.normalizedAbsoluteValue L x : ℝ) < 1 := by exact_mod_cast hlt
  rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx] at hltR; push_cast at hltR
  by_contra hle; push Not at hle
  exact not_lt_of_ge (one_le_zpow₀ (residue_card_gt_one (L := L)).le (by omega)) hltR

private lemma abs_le_of_toAdd_le {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Multiplicative.toAdd (TauCeti.normalizedValuation L (Units.mk0 y hy)) ≤
      Multiplicative.toAdd (TauCeti.normalizedValuation L (Units.mk0 x hx))) :
    (TauCeti.normalizedAbsoluteValue L x : ℝ) ≤ (TauCeti.normalizedAbsoluteValue L y : ℝ) := by
  rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx,
    TauCeti.normalizedAbsoluteValue_apply_ne_zero y hy]
  push_cast; exact zpow_le_zpow_right₀ (residue_card_gt_one (L := L)).le (by omega)

private lemma isUnit_valSubring_iff_valuation_eq_one
    {L : Type u} [Field L] [ValuativeRel L]
    (a : ↥(ValuativeRel.valuation L).valuationSubring) :
    IsUnit a ↔ ValuativeRel.valuation L a.val = 1 := by
  constructor
  · rintro ⟨u, hu⟩
    have hu' : IsUnit (⟨a.val, a.property⟩ : ↥(ValuativeRel.valuation L).integer) :=
      isUnit_iff_exists_inv.mpr ⟨⟨u.inv.val, u.inv.property⟩, Subtype.ext (by simp [← hu])⟩
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation L))).mp hu'
  · intro hv
    obtain ⟨u, hu⟩ := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation L))).mpr hv
    exact isUnit_iff_exists_inv.mpr ⟨⟨u.inv.val, u.inv.property⟩, Subtype.ext (by simp [← hu])⟩

private def pointCast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  h ▸ AddEquiv.refl _

private lemma pointCast_xCoord {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) (P : W₁.Point) :
    (pointCast h P).xCoord = P.xCoord := by subst h; rfl

private lemma xCoord_map_algHom {K L Ω : Type*} [Field K] [Field L] [Field Ω]
    [DecidableEq L] [DecidableEq Ω] [Algebra K L] [Algebra K Ω]
    (W : WeierstrassCurve K) (f : L →ₐ[K] Ω) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f Q).xCoord = f Q.xCoord := by
  cases Q with
  | zero =>
    change (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f 0).xCoord =
      f (0 : (W.baseChange L).toAffine.Point).xCoord
    rw [WeierstrassCurve.Affine.Point.map_zero, WeierstrassCurve.Affine.Point.xCoord_zero,
      WeierstrassCurve.Affine.Point.xCoord_zero, map_zero]
  | some x y hxy =>
    rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.xCoord_some,
      WeierstrassCurve.Affine.Point.xCoord_some]

private lemma yCoord_map_algHom {K L Ω : Type*} [Field K] [Field L] [Field Ω]
    [DecidableEq L] [DecidableEq Ω] [Algebra K L] [Algebra K Ω]
    (W : WeierstrassCurve K) (f : L →ₐ[K] Ω) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f Q).yCoord = f Q.yCoord := by
  cases Q with
  | zero =>
    change (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f 0).yCoord =
      f (0 : (W.baseChange L).toAffine.Point).yCoord
    rw [WeierstrassCurve.Affine.Point.map_zero, WeierstrassCurve.Affine.Point.yCoord_zero,
      WeierstrassCurve.Affine.Point.yCoord_zero, map_zero]
  | some x y hxy =>
    rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.yCoord_some,
      WeierstrassCurve.Affine.Point.yCoord_some]

private lemma dvr_valuation_le_one_iff_isInteger
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (x : K) :
    (IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R)) x ≤ 1 ↔ IsLocalization.IsInteger R x := by
  constructor
  · intro h
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun w ↦ ?_
    have hw : w = IsDiscreteValuationRing.maximalIdeal R :=
      IsDedekindDomain.HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)
    rw [hw]; exact h
  · rintro ⟨r, rfl⟩
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ r

private lemma dvr_valuation_eq_one_imp_normalizedValuation_eq_one
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {x : K} (hx : (IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal ↥(ValuativeRel.valuation K).integer)) x = 1)
    (hx0 : x ≠ 0) :
    TauCeti.normalizedValuation K (Units.mk0 x hx0) = 1 := by
  let O_K := ↥(ValuativeRel.valuation K).integer
  rw [TauCeti.normalizedValuation_eq_one_iff]
  obtain ⟨⟨a, ha⟩, ha_eq⟩ := (dvr_valuation_le_one_iff_isInteger (R := O_K) x).mp (le_of_eq hx)
  obtain ⟨⟨b, hb⟩, hb_eq⟩ :=
    (dvr_valuation_le_one_iff_isInteger (R := O_K) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
  have hle1 : ValuativeRel.valuation K x ≤ 1 := by have : x = a := ha_eq.symm; rw [this]; exact ha
  have hle2 : ValuativeRel.valuation K x⁻¹ ≤ 1 := by
    have : x⁻¹ = b := hb_eq.symm; rw [this]; exact hb
  rw [map_inv₀] at hle2
  exact le_antisymm hle1
    ((inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0))).mp hle2)

private lemma isElliptic_integralModel_of_hasGoodReduction
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : W.HasGoodReduction ↥(ValuativeRel.valuation K).integer)
    [W.IsIntegral ↥(ValuativeRel.valuation K).integer] :
    (W.integralModel ↥(ValuativeRel.valuation K).integer).IsElliptic := by
  let O_K := ↥(ValuativeRel.valuation K).integer
  have hΔ_eq : algebraMap O_K K (W.integralModel O_K).Δ = W.Δ := by
    rw [← WeierstrassCurve.map_Δ]
    exact congrArg WeierstrassCurve.Δ (WeierstrassCurve.baseChange_integralModel_eq O_K W)
  have hΔ_unit : IsUnit (W.integralModel O_K).Δ := by
    have h1 := dvr_valuation_eq_one_imp_normalizedValuation_eq_one
      ((WeierstrassCurve.hasGoodReduction_iff O_K W).mp hgood).2
      (by rw [← WeierstrassCurve.coe_Δ']; exact W.Δ'.ne_zero)
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation K))).mpr
      (by rw [hΔ_eq]; exact (TauCeti.normalizedValuation_eq_one_iff _).mp h1)
  exact ⟨hΔ_unit.unit, hΔ_unit.unit_spec⟩

private def ringOfIntegersToValSubring
    {K L : Type u} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] :
    ↥(ValuativeRel.valuation K).integer →+* ↥(ValuativeRel.valuation L).valuationSubring where
  toFun a := ⟨algebraMap K L a.val,
    (ValuativeExtension.valuation_algebraMap_le_one_iff a.val).mpr a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)

private lemma isLocalHom_ringOfIntegersToValSubring
    {K L : Type u} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] :
    IsLocalHom (ringOfIntegersToValSubring (K := K) (L := L)) := ⟨fun a ha ↦ by
  have hv : ValuativeRel.valuation L (algebraMap K L a.val) = 1 :=
    (isUnit_valSubring_iff_valuation_eq_one (ringOfIntegersToValSubring a)).mp ha
  have ha_ne : a.val ≠ 0 := fun h0 ↦ by rw [h0, map_zero, map_zero] at hv; exact zero_ne_one hv
  have hinvL : ValuativeRel.valuation L (algebraMap K L a.val⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀, hv, inv_one]
  have hinv : ValuativeRel.valuation K a.val⁻¹ ≤ 1 :=
    (ValuativeExtension.valuation_algebraMap_le_one_iff a.val⁻¹).mp hinvL
  rw [map_inv₀] at hinv
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (ValuativeRel.valuation K))).mpr
    (le_antisymm a.property
      ((inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha_ne))).mp hinv))⟩

/-! ### Section 2: Formal group `nsmulSeries` bridge over a nonarchimedean local field -/

/-- Over a characteristic-zero nonarchimedean local field `L`, the `p`-torsion points in the kernel
of reduction of an integral elliptic Weierstrass model `W_int` embed injectively into the open unit
disk as roots of the formal-group multiplication-by-`p` series `[p](T)`. -/
theorem exists_formalGroup_nsmulSeries_root_of_kerReduction
    {L : Type u} [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq L]
    (W_int : WeierstrassCurve ↥(ValuativeRel.valuation L).valuationSubring) [W_int.IsElliptic]
    (p : ℕ) :
    ∃ zOf : {P : (W_int.baseChange L).toAffine.Point //
        p • P = 0 ∧ (P = 0 ∨ 1 < ValuativeRel.valuation L P.xCoord)} → L,
      Function.Injective zOf ∧
      (∀ P, zOf P = 0 ↔ P.val = 0) ∧
      (∀ P, TauCeti.normalizedAbsoluteValue L (zOf P) < 1) ∧
      (∀ P, (∑' n : ℕ,
        algebraMap ↥(ValuativeRel.valuation L).valuationSubring L
          ((W_int.formalGroup.nsmulSeries p).coeff n) * (zOf P) ^ n) = 0) := by
  let N_L : NormedField L := TauCeti.normalizedNormedField L
  have hU_L : @IsUltrametricDist L N_L.toPseudoMetricSpace.toDist :=
    TauCeti.normalizedNormedField_isUltrametricDist L
  let O_L := ↥(ValuativeRel.valuation L).valuationSubring
  let u_L := TauCeti.maximalPrime L
  let L_hat := u_L.adicCompletion L
  let O_hat := ↥(u_L.adicCompletionIntegers L)
  let _ : DecidableEq L_hat := Classical.decEq _
  let e_L : L ≃+* L_hat := RingEquiv.ofBijective (algebraMap L L_hat)
    (TauCeti.bijective_algebraMap_adicCompletion_maximalPrime L)
  have hval_u : ∀ x : L, Valued.v (e_L x) = u_L.valuation L x := fun x ↦ by
    change Valued.v (algebraMap L L_hat x) = u_L.valuation L x
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have hle_iff : ∀ x : L, u_L.valuation L x ≤ 1 ↔ ValuativeRel.valuation L x ≤ 1 := fun x ↦ by
    have hu_eq : u_L = IsDiscreteValuationRing.maximalIdeal O_L :=
      IsDedekindDomain.HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal u_L.isMaximal)
    rw [hu_eq, dvr_valuation_le_one_iff_isInteger (R := O_L)]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  let e_O : O_L ≃+* O_hat :=
    { toFun := fun a ↦
        ⟨e_L a.val, by change Valued.v (e_L a.val) ≤ 1; rw [hval_u, hle_iff]; exact a.property⟩
      invFun := fun b ↦ ⟨e_L.symm b.val, by
        change ValuativeRel.valuation L (e_L.symm b.val) ≤ 1
        rw [← hle_iff, ← hval_u, e_L.apply_symm_apply]; exact b.property⟩
      left_inv := fun a ↦ Subtype.ext (e_L.symm_apply_apply a.val)
      right_inv := fun b ↦ Subtype.ext (e_L.apply_symm_apply b.val)
      map_mul' := fun a b ↦ Subtype.ext (map_mul e_L a.val b.val)
      map_add' := fun a b ↦ Subtype.ext (map_add e_L a.val b.val) }
  let C : WeierstrassCurve O_hat := W_int.map e_O.toRingHom
  have _ : C.IsElliptic := ⟨Units.map e_O.toRingHom.toMonoidHom W_int.Δ', by
    change e_O.toRingHom W_int.Δ' = (W_int.map e_O.toRingHom).Δ
    rw [WeierstrassCurve.map_Δ, WeierstrassCurve.coe_Δ']⟩
  have _ : (C.baseChange L_hat).IsElliptic := inferInstance
  have hC_eq : W_int.toAffine.baseChange L_hat = (C.baseChange L_hat).toAffine := by
    change W_int.map (algebraMap O_L L_hat) =
      (W_int.map e_O.toRingHom).map (algebraMap O_hat L_hat)
    rw [WeierstrassCurve.map_map]; congr 1
  let eL_alg : L →ₐ[O_L] L_hat := { e_L.toRingHom with commutes' := fun _ ↦ rfl }
  let mapPt : (W_int.baseChange L).toAffine.Point →+ (C.baseChange L_hat).toAffine.Point :=
    (pointCast hC_eq).toAddMonoidHom.comp
      (WeierstrassCurve.Affine.Point.map (W' := W_int.toAffine) eL_alg)
  have hmapPt_inj : Function.Injective mapPt :=
    (pointCast hC_eq).injective.comp
      (WeierstrassCurve.Affine.Point.map_injective (W' := W_int.toAffine) eL_alg)
  have hmapPt_xCoord : ∀ P : (W_int.baseChange L).toAffine.Point,
      (mapPt P).xCoord = e_L P.xCoord := fun P ↦ by
    change (pointCast hC_eq
      (WeierstrassCurve.Affine.Point.map (W' := W_int.toAffine) eL_alg P)).xCoord = _
    rw [pointCast_xCoord]
    cases P with
    | zero => simp [eL_alg]
    | some _ =>
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.xCoord_some,
        WeierstrassCurve.Affine.Point.xCoord_some]; rfl
  have hmem_ker : ∀ P : {P : (W_int.baseChange L).toAffine.Point //
      p • P = 0 ∧ (P = 0 ∨ 1 < ValuativeRel.valuation L P.xCoord)},
      mapPt P.val ∈ WeierstrassCurve.kerReduction u_L C := fun P ↦ by
    rw [WeierstrassCurve.mem_kerReduction_iff, WeierstrassCurve.Affine.Point.reduction_eq_zero_iff]
    rcases P.property.2 with h0 | hgt
    · left; rw [h0, map_zero]
    · right; rw [hmapPt_xCoord, hval_u, ← not_le, hle_iff, not_le]; exact hgt
  let e_fg := WeierstrassCurve.formalPointAddEquivKerReduction u_L C
  let φ : O_hat →+* L := e_L.symm.toRingHom.comp (u_L.adicCompletionIntegers L).subtype
  have hφ_eq : ∀ a : O_L, φ (e_O a) = algebraMap O_L L a := fun a ↦ e_L.symm_apply_apply a.val
  have hφ_inj : Function.Injective φ := e_L.symm.injective.comp Subtype.val_injective
  have hφ_lt_one : ∀ y : O_hat, y ∈ IsLocalRing.maximalIdeal O_hat →
      TauCeti.normalizedAbsoluteValue L (φ y) < 1 := fun y hy ↦ by
    have hnu : ¬ IsUnit (e_O.symm y) := fun hu ↦ (IsLocalRing.mem_maximalIdeal y).mp hy
      (by simpa only [RingEquiv.coe_toRingHom, e_O.apply_symm_apply]
        using hu.map e_O.toRingHom)
    have hval_lt : ValuativeRel.valuation L (φ y) < 1 :=
      lt_of_le_of_ne (e_O.symm y).property fun h1 ↦
        hnu ((isUnit_valSubring_iff_valuation_eq_one _).mpr h1)
    exact (TauCeti.normalizedAbsoluteValue_lt_one_iff (φ y)).mpr hval_lt
  have hφ_cont : @Continuous O_hat L _ N_L.toUniformSpace.toTopologicalSpace φ := by
    obtain ⟨π, hπ_unif⟩ := TauCeti.exists_isUniformizer L
    obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible L π).mp hπ_unif
    have hπ_val : Multiplicative.toAdd (TauCeti.normalizedValuation L π) = 1 := by
      have hu : π = Units.mk0 (ϖ : L)
          ((map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hϖ_irr.ne_zero) :=
        Units.ext hϖ_eq.symm
      rw [hu, TauCeti.normalizedValuation_irreducible hϖ_irr, toAdd_ofAdd]
    have hπ_lt : (TauCeti.normalizedAbsoluteValue L (π : L) : ℝ) < 1 := by
      rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero (π : L) π.ne_zero]
      have hu : Units.mk0 (π : L) π.ne_zero = π := Units.ext rfl
      rw [hu, hπ_val, zpow_neg_one]; push_cast; exact inv_lt_one_of_one_lt₀ residue_card_gt_one
    exact @continuous_ringHom_of_pow_bound O_hat L _ _ _ N_L hU_L (IsLocalRing.maximalIdeal O_hat) _
      φ (TauCeti.normalizedAbsoluteValue L (π : L) : ℝ) (NNRat.cast_nonneg _) hπ_lt
      (fun x ↦ by
        change @Norm.norm L N_L.toNorm (φ x) ≤ 1; rw [TauCeti.normalizedNormedField_norm_def]
        exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one (φ x)).mp
          (e_O.symm x).property)
      (fun y hy ↦ by
        change @Norm.norm L N_L.toNorm (φ y) ≤ _; rw [TauCeti.normalizedNormedField_norm_def]
        by_cases hy0 : φ y = 0
        · rw [hy0, map_zero, NNRat.cast_zero]; exact NNRat.cast_nonneg _
        · have hu : Units.mk0 (π : L) π.ne_zero = π := Units.ext rfl
          exact abs_le_of_toAdd_le hy0 π.ne_zero
            (by rw [hu, hπ_val]; exact one_le_toAdd_of_abs_lt_one hy0 (hφ_lt_one y hy)))
  let zOf : {P : (W_int.baseChange L).toAffine.Point //
      p • P = 0 ∧ (P = 0 ∨ 1 < ValuativeRel.valuation L P.xCoord)} → L :=
    fun P ↦ φ (e_fg.symm ⟨mapPt P.val, hmem_ker P⟩).val
  refine ⟨zOf, ?_, ?_, fun P ↦ hφ_lt_one _ (e_fg.symm ⟨mapPt P.val, hmem_ker P⟩).property, ?_⟩
  · intro P Q h
    exact Subtype.ext (hmapPt_inj (congrArg Subtype.val
      (e_fg.symm.injective (WeierstrassCurve.FormalGroupPoint.ext (hφ_inj h)))))
  · intro P; constructor
    · intro h0
      have h0' : (e_fg.symm ⟨mapPt P.val, hmem_ker P⟩).val = 0 :=
        hφ_inj (h0.trans (map_zero φ).symm)
      have h2 := e_fg.symm.injective ((WeierstrassCurve.FormalGroupPoint.ext h0').trans
        (map_zero e_fg.symm).symm)
      exact hmapPt_inj ((congrArg Subtype.val h2).trans (map_zero mapPt).symm)
    · intro h0
      have h1 : (⟨mapPt P.val, hmem_ker P⟩ : ↥(WeierstrassCurve.kerReduction u_L C)) = 0 :=
        Subtype.ext (by change mapPt P.val = 0; rw [h0, map_zero])
      change φ (e_fg.symm ⟨mapPt P.val, hmem_ker P⟩).val = 0
      rw [h1, map_zero]; exact map_zero φ
  · intro P
    let Q := e_fg.symm ⟨mapPt P.val, hmem_ker P⟩
    have hQp : p • Q = 0 := by
      dsimp only [Q]; rw [← map_nsmul]
      have hsub0 :
          p • (⟨mapPt P.val, hmem_ker P⟩ : ↥(WeierstrassCurve.kerReduction u_L C)) = 0 :=
        Subtype.ext (by change p • mapPt P.val = 0; rw [← map_nsmul, P.property.1, map_zero])
      rw [hsub0, map_zero]
    have heval0 :
        PowerSeries.eval₂ (RingHom.id O_hat) Q.val (C.formalGroup.nsmulSeries p) = 0 := by
      rw [← WeierstrassCurve.FormalGroupPoint.coe_nsmul p Q, hQp]; rfl
    have hhasSum := PowerSeries.hasSum_eval₂ (φ := RingHom.id O_hat) (a := Q.val)
      continuous_id Q.hasEval (C.formalGroup.nsmulSeries p)
    rw [heval0] at hhasSum
    have hφ_cont' : Continuous φ :=
      @Eq.subst (TopologicalSpace L) (fun t ↦ @Continuous O_hat L _ t φ) _ _
        (TauCeti.normalizedNormedField_topology_eq L) hφ_cont
    have htsum : (∑' n : ℕ, φ ((C.formalGroup.nsmulSeries p).coeff n * Q.val ^ n)) = 0 := by
      have h := hhasSum.map φ.toAddMonoidHom hφ_cont'
      rw [map_zero] at h; exact h.tsum_eq
    refine (tsum_congr fun n ↦ ?_).trans htsum
    simp only [map_mul, map_pow]
    congr 1
    have hmap_ser : C.formalGroup.nsmulSeries p =
        PowerSeries.map e_O.toRingHom (W_int.formalGroup.nsmulSeries p) := by
      dsimp only [C]; rw [WeierstrassCurve.map_formalGroup, FormalGroup.map_nsmulSeries]
    rw [hmap_ser, PowerSeries.coeff_map]; exact (hφ_eq _).symm

/-- If the reduced formal group of an integral elliptic Weierstrass curve over `𝒪_K` has finite
height `h`, then `[p](T) = ∑ cₙ Tⁿ ∈ 𝒪_K[[T]]` satisfies `c₀ = 0`, `c₁ = p`, `cₙ ∈ 𝔪_K` for all
`n < p^h`, and `c_{p^h} ∈ 𝒪_Kˣ`. -/
theorem coeff_nsmulSeries_of_formalGroup_height
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p]
    (W_int : WeierstrassCurve ↥(ValuativeRel.valuation K).integer) [W_int.IsElliptic] {h : ℕ}
    (hheight : (W_int.map
      (IsLocalRing.residue ↥(ValuativeRel.valuation K).integer)).formalGroup.height p = ↑h) :
    let O_K := ↥(ValuativeRel.valuation K).integer
    (W_int.formalGroup.nsmulSeries p).coeff 0 = 0 ∧
    (W_int.formalGroup.nsmulSeries p).coeff 1 = p ∧
    (∀ n < p ^ h, IsLocalRing.residue O_K ((W_int.formalGroup.nsmulSeries p).coeff n) = 0) ∧
    IsUnit ((W_int.formalGroup.nsmulSeries p).coeff (p ^ h)) := by
  let O_K := ↥(ValuativeRel.valuation K).integer; let res := IsLocalRing.residue O_K
  let W_red := W_int.map res
  have _ : W_red.IsElliptic := ⟨Units.map res.toMonoidHom W_int.Δ', by
    change res W_int.Δ' = (W_int.map res).Δ; rw [WeierstrassCurve.map_Δ, WeierstrassCurve.coe_Δ']⟩
  have hord : (W_red.formalGroup.nsmulSeries p).order = ↑(p ^ h) :=
    (FormalGroup.height_eq_natCast_iff W_red.formalGroup).mp hheight
  have hmap_ser : W_red.formalGroup.nsmulSeries p =
      PowerSeries.map res (W_int.formalGroup.nsmulSeries p) := by
    dsimp only [W_red]; rw [WeierstrassCurve.map_formalGroup, FormalGroup.map_nsmulSeries]
  refine ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff]
             exact FormalGroup.constantCoeff_nsmulSeries _ _,
    FormalGroup.coeff_one_nsmulSeries _ _, ?_, ?_⟩
  · intro n hn
    have h0 := PowerSeries.coeff_of_lt_order n (by rw [hord]; exact_mod_cast hn)
    rwa [hmap_ser, PowerSeries.coeff_map] at h0
  · have hne_ser : W_red.formalGroup.nsmulSeries p ≠ 0 := fun h0 ↦ by
      rw [h0, PowerSeries.order_zero] at hord; exact ENat.top_ne_natCast (p ^ h) hord
    have hne : (W_red.formalGroup.nsmulSeries p).coeff (p ^ h) ≠ 0 := by
      have hc := PowerSeries.coeff_order hne_ser; rwa [hord, ENat.toNat_natCast] at hc
    rw [hmap_ser, PowerSeries.coeff_map] at hne
    by_contra hnu
    exact hne ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))

/-! ### Section 3: Supersingular obstruction to a Galois-invariant `p`-torsion line -/

private lemma normal_intermediateField_of_gal_stable
    {K : Type u} [Field K]
    (L : IntermediateField K (AlgebraicClosure K))
    (hstab : ∀ σ : Gal(AlgebraicClosure K/K), ∀ z ∈ L, σ z ∈ L) :
    Normal K L := by
  let Ω := AlgebraicClosure K
  let _ : DecidableEq Ω := Classical.decEq _
  let _ : DecidableEq L := Classical.decEq _
  refine Normal.mk fun x ↦ ?_
  have hsplits_Ω : (Polynomial.map (algebraMap K Ω) (minpoly K x)).Splits := IsAlgClosed.splits _
  have hroots_mem : ∀ r ∈ (Polynomial.map (algebraMap K Ω) (minpoly K x)).roots, r ∈ L := by
    intro r hr
    have hne : Polynomial.map (algebraMap K Ω) (minpoly K x) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
    have hroot : Polynomial.aeval r (minpoly K x) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots hne).mp hr
    have hmin_eq : minpoly K x.val = minpoly K x := minpoly.algHom_eq L.val L.val.injective x
    let E := IntermediateField.adjoin K {x.val}
    let gen : E := IntermediateField.AdjoinSimple.gen K x.val
    have hmin_gen : minpoly K gen = minpoly K x.val :=
      (minpoly.algHom_eq E.val E.val.injective gen).symm
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) x.val)
    have hpb : Polynomial.aeval r (minpoly K pb.gen) = 0 := by
      rw [IntermediateField.adjoin.powerBasis_gen, hmin_gen, hmin_eq]; exact hroot
    let f₀ : E →ₐ[K] Ω := pb.lift r hpb
    let g : Ω →ₐ[K] Ω := f₀.liftNormal Ω
    let σ : Gal(Ω/K) :=
      AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective₂ g (AlgHom.id K Ω)).1
    have hσx : σ x.val = r := (f₀.liftNormal_commutes Ω gen).trans (pb.lift_gen r hpb)
    exact hσx ▸ hstab σ x.val x.property
  rw [Polynomial.splits_iff_card_roots]
  have hcard_Ω : (Polynomial.map (algebraMap K Ω) (minpoly K x)).roots.card =
      (minpoly K x).natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap K Ω), ← Polynomial.splits_iff_card_roots]
    exact hsplits_Ω
  have hmap_eq : Polynomial.map (algebraMap K Ω) (minpoly K x) =
      Polynomial.map L.val.toRingHom (Polynomial.map (algebraMap K L) (minpoly K x)) := by
    rw [Polynomial.map_map]; congr 1
  refine le_antisymm (Polynomial.card_roots' _) ?_
  rw [Polynomial.natDegree_map, ← hcard_Ω]
  have hcnt_map : ∀ (m : Multiset L) (r : L), Multiset.count (L.val r) (m.map L.val) =
      Multiset.count r m := fun m r ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.count_cons, ih]
      by_cases h : r = a
      · subst h; simp
      · simp [h]
  have hsub : (Polynomial.map (algebraMap K Ω) (minpoly K x)).roots ≤
      (Polynomial.map (algebraMap K L) (minpoly K x)).roots.map L.val := by
    rw [Multiset.le_iff_count]; intro r
    by_cases hr : r ∈ (Polynomial.map (algebraMap K Ω) (minpoly K x)).roots
    · have hrL : r ∈ L := hroots_mem r hr
      have h1 := hcnt_map (Polynomial.map (algebraMap K L) (minpoly K x)).roots ⟨r, hrL⟩
      change Multiset.count r _ = _ at h1
      rw [h1, hmap_eq, Polynomial.count_roots, Polynomial.count_roots]
      change Polynomial.rootMultiplicity (L.val.toRingHom ⟨r, hrL⟩)
          (Polynomial.map L.val.toRingHom (Polynomial.map (algebraMap K L) (minpoly K x))) ≤ _
      rw [← Polynomial.eq_rootMultiplicity_map L.val.injective]
    · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _
  exact (Multiset.card_le_card hsub).trans (by simp)

private lemma norm_algebraMap_le_norm_prime_of_residue_zero
    {K L : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {p : ℕ} (hp : p.Prime)
    (hp_unif : Multiplicative.toAdd
      (TauCeti.normalizedValuation K (Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero))) = 1)
    (a : ↥(ValuativeRel.valuation K).integer)
    (ha_res : IsLocalRing.residue ↥(ValuativeRel.valuation K).integer a = 0) :
    let N_L : NormedField L := TauCeti.normalizedNormedField L
    @Norm.norm L N_L.toNorm (algebraMap K L (algebraMap _ K a)) ≤
      @Norm.norm L N_L.toNorm (p : L) := by
  let O_K := ↥(ValuativeRel.valuation K).integer
  let N_L : NormedField L := TauCeti.normalizedNormedField L
  change @Norm.norm L N_L.toNorm (algebraMap K L (algebraMap O_K K a)) ≤
    @Norm.norm L N_L.toNorm (p : L)
  rw [TauCeti.normalizedNormedField_norm_def, TauCeti.normalizedNormedField_norm_def]
  by_cases ha0 : a = 0
  · rw [ha0, map_zero, map_zero, map_zero, NNRat.cast_zero]; exact NNRat.cast_nonneg _
  · have hmem_mK := (IsLocalRing.residue_eq_zero_iff a).mp ha_res
    have haK_ne0 : algebraMap O_K K a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O_K K)).mpr ha0
    have hlt1 : ValuativeRel.valuation K (algebraMap O_K K a) < 1 :=
      lt_of_le_of_ne a.property fun h1 ↦
        ((IsLocalRing.mem_maximalIdeal a).mp hmem_mK)
          ((Valuation.Integers.isUnit_iff_valuation_eq_one
            (Valuation.integer.integers (ValuativeRel.valuation K))).mpr h1)
    have hvalK_ge1 := one_le_toAdd_of_abs_lt_one haK_ne0
      ((TauCeti.normalizedAbsoluteValue_lt_one_iff _).mpr hlt1)
    have haL_ne0 : algebraMap K L (algebraMap O_K K a) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr haK_ne0
    have hpL_ne0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 := TauCeti.toAdd_normalizedValuation_algebraMap (K := K) (L := L)
      (Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero))
    have h2 := TauCeti.toAdd_normalizedValuation_algebraMap (K := K) (L := L)
      (Units.mk0 (algebraMap O_K K a) haK_ne0)
    have hu1 : Units.map (algebraMap K L : K →* L)
        (Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero)) = Units.mk0 (p : L) hpL_ne0 :=
      Units.ext (by simp)
    have hu2 : Units.map (algebraMap K L : K →* L)
        (Units.mk0 (algebraMap O_K K a) haK_ne0) =
        Units.mk0 (algebraMap K L (algebraMap O_K K a)) haL_ne0 := Units.ext rfl
    rw [hu1, hp_unif, mul_one] at h1; rw [hu2] at h2
    exact abs_le_of_toAdd_le haL_ne0 hpL_ne0 (by rw [h1, h2]; nlinarith)

private lemma psq_sub_one_le_ramificationIndex_of_norm_eq
    {K L : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {p : ℕ} (hp : p.Prime)
    (hp_unif : Multiplicative.toAdd
      (TauCeti.normalizedValuation K (Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero))) = 1)
    {z : L} (hz_ne0 : z ≠ 0) (hz_lt : TauCeti.normalizedAbsoluteValue L z < 1)
    (hnorm_p_eq :
      let N_L : NormedField L := TauCeti.normalizedNormedField L
      @Norm.norm L N_L.toNorm (p : L) = (@Norm.norm L N_L.toNorm z) ^ (p ^ 2 - 1)) :
    p ^ 2 - 1 ≤ TauCeti.ramificationIndex K L := by
  have hpL_ne0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval_pL : Multiplicative.toAdd (TauCeti.normalizedValuation L (Units.mk0 (p : L) hpL_ne0)) =
      (TauCeti.ramificationIndex K L : ℤ) := by
    have h := TauCeti.toAdd_normalizedValuation_algebraMap (K := K) (L := L)
      (Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero))
    have hu : Units.map (algebraMap K L : K →* L)
        (Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero)) = Units.mk0 (p : L) hpL_ne0 :=
      Units.ext (by simp)
    rw [hu, hp_unif, mul_one] at h; exact h
  have hval_eq : ((p ^ 2 - 1 : ℕ) : ℤ) *
      Multiplicative.toAdd (TauCeti.normalizedValuation L (Units.mk0 z hz_ne0)) =
      (TauCeti.ramificationIndex K L : ℤ) := by
    rw [← hval_pL]
    dsimp only at hnorm_p_eq
    rw [TauCeti.normalizedNormedField_norm_def, TauCeti.normalizedNormedField_norm_def,
      TauCeti.normalizedAbsoluteValue_apply_ne_zero _ hpL_ne0,
      TauCeti.normalizedAbsoluteValue_apply_ne_zero _ hz_ne0] at hnorm_p_eq
    set qR : ℝ :=
      (Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) : ℝ)
    have hpow_eq :
        qR ^ (-Multiplicative.toAdd (TauCeti.normalizedValuation L (Units.mk0 (p : L) hpL_ne0))) =
        qR ^ ((-Multiplicative.toAdd (TauCeti.normalizedValuation L (Units.mk0 z hz_ne0))) *
          ((p ^ 2 - 1 : ℕ) : ℤ)) := by
      rw [zpow_mul, zpow_natCast]; push_cast at hnorm_p_eq; exact hnorm_p_eq
    have hinj :=
      (StrictMono.injective (zpow_right_strictMono₀ (residue_card_gt_one (L := L)))) hpow_eq
    linarith
  have hvz_ge1 := one_le_toAdd_of_abs_lt_one hz_ne0 hz_lt
  have hleZ : ((p ^ 2 - 1 : ℕ) : ℤ) ≤ (TauCeti.ramificationIndex K L : ℤ) := by
    rw [← hval_eq]
    calc ((p ^ 2 - 1 : ℕ) : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) * 1 := (mul_one _).symm
      _ ≤ ((p ^ 2 - 1 : ℕ) : ℤ) * _ := mul_le_mul_of_nonneg_left hvz_ge1 (Nat.cast_nonneg _)
  exact_mod_cast hleZ

private lemma psq_sub_one_le_finrank_of_supersingular_torsion
    {K L : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq L]
    [Algebra K L] [ValuativeExtension K L]
    {p : ℕ} (hp : p.Prime)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p]
    (hp_unif : Multiplicative.toAdd
      (TauCeti.normalizedValuation K (Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero))) = 1)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : W.HasGoodReduction ↥(ValuativeRel.valuation K).integer)
    [W.IsIntegral ↥(ValuativeRel.valuation K).integer]
    (hss : ((W.integralModel ↥(ValuativeRel.valuation K).integer).map
      (IsLocalRing.residue ↥(ValuativeRel.valuation K).integer)).IsSupersingular p)
    (Q₀ : (W.baseChange L).toAffine.Point) (hQ₀_ne : Q₀ ≠ 0) (hQ₀_tor : p • Q₀ = 0) :
    p ^ 2 - 1 ≤ Module.finrank K L := by
  let O_K := ↥(ValuativeRel.valuation K).integer
  have _ : Fact p.Prime := ⟨hp⟩
  let W_int : WeierstrassCurve O_K := W.integralModel O_K
  have _ : W_int.IsElliptic := isElliptic_integralModel_of_hasGoodReduction W hgood
  let W_red := W_int.map (IsLocalRing.residue O_K)
  have _ : W_red.IsElliptic := ⟨Units.map (IsLocalRing.residue O_K).toMonoidHom W_int.Δ', by
    change IsLocalRing.residue O_K W_int.Δ' = W_red.Δ
    rw [WeierstrassCurve.map_Δ, WeierstrassCurve.coe_Δ']⟩
  have hheight2 : W_red.formalGroup.height p = 2 :=
    (WeierstrassCurve.isSupersingular_iff_height_formalGroup_eq_two W_red).mp hss
  let N_L : NormedField L := TauCeti.normalizedNormedField L
  have hCS_L : @CompleteSpace L N_L.toUniformSpace := TauCeti.normalizedNormedField_completeSpace L
  have hU_L : @IsUltrametricDist L N_L.toPseudoMetricSpace.toDist :=
    TauCeti.normalizedNormedField_isUltrametricDist L
  let O_L := ↥(ValuativeRel.valuation L).valuationSubring
  let k_L := IsLocalRing.ResidueField O_L
  let _ : DecidableEq k_L := Classical.decEq _
  let _ : DecidableEq (AlgebraicClosure k_L) := Classical.decEq _
  let ι_O : O_K →+* O_L := ringOfIntegersToValSubring
  have _ : IsLocalHom ι_O := isLocalHom_ringOfIntegersToValSubring
  let W_int_L : WeierstrassCurve O_L := W_int.map ι_O
  have hW_int_L_ell : W_int_L.IsElliptic :=
    ⟨Units.map ι_O.toMonoidHom W_int.Δ', by
      change ι_O W_int.Δ' = W_int_L.Δ; rw [WeierstrassCurve.map_Δ, WeierstrassCurve.coe_Δ']⟩
  have hW_L_eq : W.baseChange L = W_int_L.baseChange L := by
    rw [← WeierstrassCurve.baseChange_integralModel_eq O_K W]
    change (W_int.map (algebraMap O_K K)).map (algebraMap K L) =
      (W_int.map ι_O).map (algebraMap O_L L)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
  have _ : (W.baseChange L).IsIntegral O_L :=
    (WeierstrassCurve.isIntegral_iff O_L (W.baseChange L)).mpr ⟨W_int_L, hW_L_eq⟩
  have hmodel_eq : (W.baseChange L).integralModel O_L = W_int_L :=
    WeierstrassCurve.map_injective (IsFractionRing.injective O_L L)
      ((WeierstrassCurve.baseChange_integralModel_eq O_L (W.baseChange L)).trans hW_L_eq)
  have _ : ((W.baseChange L).integralModel O_L).IsElliptic := hmodel_eq.symm ▸ hW_int_L_ell
  have hred0 : WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange L).toAffine)
      (ValuativeRel.valuation L) Q₀ = 0 := by
    let W_red_L := ((W.baseChange L).integralModel O_L).map (IsLocalRing.residue O_L)
    let _ : Algebra (IsLocalRing.ResidueField O_K) k_L :=
      (IsLocalRing.ResidueField.map ι_O).toAlgebra
    have hbc : W_red_L = W_red.baseChange k_L := by
      change ((W.baseChange L).integralModel O_L).map (IsLocalRing.residue O_L) =
        (W_int.map (IsLocalRing.residue O_K)).map (IsLocalRing.ResidueField.map ι_O)
      rw [hmodel_eq]; dsimp only [W_int_L]
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
    have hss_all := (WeierstrassCurve.isSupersingular_iff_forall (W := W_red_L) (p := p)).mp
      (by rw [hbc]; exact (WeierstrassCurve.isSupersingular_baseChange_iff k_L).mpr hss)
    have hself : W_red_L.toAffine = (W_red_L.baseChange k_L).toAffine :=
      (congrArg WeierstrassCurve.toAffine (WeierstrassCurve.map_id W_red_L)).symm
    apply (pointCast hself).injective
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W_red_L.toAffine)
      (Algebra.ofId k_L (AlgebraicClosure k_L))
    rw [map_zero, map_zero]
    exact hss_all _ (by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, hQ₀_tor, map_zero, map_zero, map_zero])
  let castL := pointCast (congrArg WeierstrassCurve.toAffine hW_L_eq)
  have hQ₀_ker : castL Q₀ = 0 ∨ 1 < ValuativeRel.valuation L (castL Q₀).xCoord := by
    rcases (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff
        (ValuativeRel.valuation L) Q₀).mp hred0 with h0 | hgt
    · left; rw [h0, map_zero]
    · right; rwa [pointCast_xCoord]
  obtain ⟨zOf, _, hz_zero_iff, hz_lt, hz_root⟩ :=
    exists_formalGroup_nsmulSeries_root_of_kerReduction W_int_L p
  let Q₀_sub : {P : (W_int_L.baseChange L).toAffine.Point //
      p • P = 0 ∧ (P = 0 ∨ 1 < ValuativeRel.valuation L P.xCoord)} :=
    ⟨castL Q₀, by rw [← map_nsmul, hQ₀_tor, map_zero], hQ₀_ker⟩
  set z : L := zOf Q₀_sub
  have hz_ne0 : z ≠ 0 := fun h0 ↦
    hQ₀_ne (castL.injective (((hz_zero_iff Q₀_sub).mp h0).trans (map_zero castL).symm))
  have hcoeff := coeff_nsmulSeries_of_formalGroup_height W_int hheight2
  let c : ℕ → L := fun n ↦ algebraMap O_L L ((W_int_L.formalGroup.nsmulSeries p).coeff n)
  have hc_map : ∀ n, (W_int_L.formalGroup.nsmulSeries p).coeff n =
      ι_O ((W_int.formalGroup.nsmulSeries p).coeff n) := fun n ↦ by
    dsimp only [W_int_L]
    rw [WeierstrassCurve.map_formalGroup, ← FormalGroup.map_nsmulSeries, PowerSeries.coeff_map]
  have hc_le_one : ∀ n, @Norm.norm L N_L.toNorm (c n) ≤ 1 := fun n ↦ by
    rw [TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp
      ((W_int_L.formalGroup.nsmulSeries p).coeff n).property
  have hc_le_p : ∀ n < p ^ 2, @Norm.norm L N_L.toNorm (c n) ≤ @Norm.norm L N_L.toNorm (p : L) :=
    fun n hn ↦ by
      have hcn_eq : c n = algebraMap K L
          (algebraMap O_K K ((W_int.formalGroup.nsmulSeries p).coeff n)) := by
        dsimp only [c]; rw [hc_map]; rfl
      rw [hcn_eq]
      exact norm_algebraMap_le_norm_prime_of_residue_zero hp hp_unif _ (hcoeff.2.2.1 n hn)
  have hc_psq : @Norm.norm L N_L.toNorm (c (p ^ 2)) = 1 := by
    have hu : IsUnit ((W_int_L.formalGroup.nsmulSeries p).coeff (p ^ 2)) := by
      rw [hc_map]; exact hcoeff.2.2.2.map ι_O
    rw [TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast (TauCeti.normalizedAbsoluteValue_eq_one_iff _).mpr
      ((isUnit_valSubring_iff_valuation_eq_one _).mp hu)
  have hnorm_p_eq : @Norm.norm L N_L.toNorm (p : L) =
      (@Norm.norm L N_L.toNorm z) ^ (p ^ 2 - 1) :=
    @norm_eq_pow_of_height_two_root L N_L hCS_L hU_L _ p hp c z
      (by dsimp only [c]; rw [hc_map, hcoeff.1, map_zero, map_zero])
      (by dsimp only [c]; rw [hc_map, hcoeff.2.1, map_natCast, map_natCast])
      hc_le_one hc_le_p hc_psq hz_ne0
      (by rw [TauCeti.normalizedNormedField_norm_def]; exact_mod_cast hz_lt Q₀_sub)
      (by
        have ht : N_L.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace L› :=
          TauCeti.normalizedNormedField_topology_eq L
        convert hz_root Q₀_sub)
  have hram_ge := psq_sub_one_le_ramificationIndex_of_norm_eq (K := K) (L := L) hp hp_unif
    hz_ne0 (hz_lt Q₀_sub) hnorm_p_eq
  have hram_le : TauCeti.ramificationIndex K L ≤ Module.finrank K L := by
    have hmul := TauCeti.ramificationIndex_mul_inertiaDegree K L
    have hf_pos := TauCeti.inertiaDegree_pos (K := K) (L := L); nlinarith
  exact hram_ge.trans hram_le

/-- **Serre's supersingular torsion obstruction**: over a characteristic-zero nonarchimedean local
field `K` whose residue field has prime characteristic `p` and in which `p` is a uniformizer, an
elliptic curve `W / K` with good reduction that admits a nontrivial proper `Gal(K̄/K)`-invariant
subgroup `H ≤ W(K̄)[p]` cannot have supersingular reduction at `p`. -/
theorem not_isSupersingular_of_galoisInvariant_torsionSubgroup
    {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DecidableEq (AlgebraicClosure K)]
    {p : ℕ} (hp : p.Prime)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p]
    (hp_unif : Multiplicative.toAdd
      (TauCeti.normalizedValuation K (Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero))) = 1)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : W.HasGoodReduction ↥(ValuativeRel.valuation K).integer)
    [W.IsIntegral ↥(ValuativeRel.valuation K).integer]
    (H : AddSubgroup (W.torsionPoints K p)) (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ σ : Field.absoluteGaloisGroup K, ∀ P ∈ H,
      Multiplicative.toAdd (W.modPGaloisRep K p σ) P ∈ H) :
    ¬ ((W.integralModel ↥(ValuativeRel.valuation K).integer).map
        (IsLocalRing.residue ↥(ValuativeRel.valuation K).integer)).IsSupersingular p := by
  intro hss
  have _ : Fact p.Prime := ⟨hp⟩
  let Ω := AlgebraicClosure K
  have hcard_Ω := natCard_torsionPoints_eq W hp.ne_zero
  have hH_card := natCard_addSubgroup_eq_prime hp hcard_Ω H hH_bot hH_top
  have _ : Finite H := Nat.finite_of_card_ne_zero (by rw [hH_card]; exact hp.ne_zero)
  obtain ⟨P₀, hP₀H, hP₀_ne⟩ : ∃ P₀ ∈ H, P₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hH_bot (eq_bot_iff.mpr hall)
  have hP₀_pt_ne : P₀.val ≠ 0 := fun h0 ↦ hP₀_ne (Subtype.ext h0)
  cases hP₀_cases : P₀.val with
  | zero => exact hP₀_pt_ne hP₀_cases
  | @some x₀ y₀ hxy₀ =>
    let L : IntermediateField K Ω := IntermediateField.adjoin K {x₀, y₀}
    have _ : FiniteDimensional K L := by
      have hpair : L = IntermediateField.adjoin K {x₀} ⊔ IntermediateField.adjoin K {y₀} := by
        rw [← IntermediateField.adjoin_union]; congr 1
      rw [hpair]
      have _ : FiniteDimensional K (IntermediateField.adjoin K {x₀}) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x₀)
      have _ : FiniteDimensional K (IntermediateField.adjoin K {y₀}) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y₀)
      exact IntermediateField.finiteDimensional_sup _ _
    let _ : DecidableEq L := Classical.decEq _
    have hx₀L : x₀ ∈ L := IntermediateField.subset_adjoin K {x₀, y₀} (by simp)
    have hy₀L : y₀ ∈ L := IntermediateField.subset_adjoin K {x₀, y₀} (by simp)
    have hxy₀L : (W.baseChange L).toAffine.Nonsingular ⟨x₀, hx₀L⟩ ⟨y₀, hy₀L⟩ := by
      have h1 : W.baseChange Ω = (W.baseChange L).map L.val := by
        change W.map (algebraMap K Ω) = (W.map (algebraMap K L)).map L.val
        rw [WeierstrassCurve.map_map]; exact congrArg W.map (L.val.comp_algebraMap).symm
      rw [h1] at hxy₀; exact (WeierstrassCurve.Affine.map_nonsingular _ L.val.injective _ _).mp hxy₀
    let Q₀ : (W.baseChange L).toAffine.Point :=
      WeierstrassCurve.Affine.Point.some ⟨x₀, hx₀L⟩ ⟨y₀, hy₀L⟩ hxy₀L
    have hQ₀_map : WeierstrassCurve.Affine.Point.map (W' := W.toAffine) L.val Q₀ = P₀.val := by
      rw [hP₀_cases]; rfl
    have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hP₀_pt_ne (by rw [← hQ₀_map, h0, map_zero])
    have hQ₀_tor : p • Q₀ = 0 :=
      WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) L.val (by
        rw [map_nsmul, map_zero, hQ₀_map]; exact AddSubgroup.torsionBy.nsmul_iff.mp P₀.property)
    have hH_cyc : ∀ Q ∈ H, ∃ a : Fin p, Q = a.val • P₀ := fun Q hQ ↦ by
      let gen : Fin p → H := fun a ↦ ⟨a.val • P₀, H.nsmul_mem hP₀H a.val⟩
      have hgen_inj : Function.Injective gen := fun a b hab ↦ by
        have hab' : a.val • P₀ = b.val • P₀ := congrArg Subtype.val hab
        have hdiff : ((a.val : ℤ) - (b.val : ℤ)) • P₀ = 0 := by
          rw [sub_zsmul, natCast_zsmul, natCast_zsmul, hab', add_neg_cancel]
        have hpP0 : (p : ℤ) • P₀ = 0 := Subtype.ext (by
          rw [natCast_zsmul]; exact AddSubgroup.torsionBy.nsmul_iff.mp P₀.property)
        have hp_dvd : (p : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) := by
          by_contra hndvd
          obtain ⟨u, w, huw⟩ :=
            (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hndvd
          exact hP₀_ne (calc P₀ = (1 : ℤ) • P₀ := (one_zsmul P₀).symm
            _ = (u * (p : ℤ) + w * ((a.val : ℤ) - (b.val : ℤ))) • P₀ := by rw [huw]
            _ = u • ((p : ℤ) • P₀) + w • (((a.val : ℤ) - (b.val : ℤ)) • P₀) := by
              rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = 0 := by rw [hpP0, hdiff, smul_zero, smul_zero, add_zero])
        obtain ⟨k, hk⟩ := hp_dvd
        have ha := a.isLt; have hb := b.isLt; have hk0 : k = 0 := by nlinarith
        exact Fin.ext (by rw [hk0, mul_zero] at hk; omega)
      obtain ⟨a, ha⟩ :=
        (hgen_inj.bijective_of_nat_card_le (by rw [Nat.card_fin, hH_card])).2 ⟨Q, hQ⟩
      exact ⟨a, (congrArg Subtype.val ha).symm⟩
    have hL_stable : ∀ σ : Gal(Ω/K), ∀ z ∈ L, σ z ∈ L := fun σ ↦ by
      have hσ_mem : ∀ z ∈ ({x₀, y₀} : Set Ω), σ z ∈ L := by
        obtain ⟨a, ha⟩ := hH_cyc _ (hH_inv σ P₀ hP₀H)
        have hpt_eq : WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom P₀.val =
            WeierstrassCurve.Affine.Point.map (W' := W.toAffine) L.val (a.val • Q₀) := by
          rw [map_nsmul, hQ₀_map]
          have h1 := congrArg Subtype.val ha
          exact (WeierstrassCurve.coe_modPGaloisRep_apply K W p σ P₀).symm.trans h1
        have hσx_eq : σ x₀ = (a.val • Q₀).xCoord.val := by
          have hx := congrArg WeierstrassCurve.Affine.Point.xCoord hpt_eq
          rw [hP₀_cases, WeierstrassCurve.Affine.Point.map_some,
            WeierstrassCurve.Affine.Point.xCoord_some, xCoord_map_algHom] at hx
          exact hx
        have hσy_eq : σ y₀ = (a.val • Q₀).yCoord.val := by
          have hy := congrArg WeierstrassCurve.Affine.Point.yCoord hpt_eq
          rw [hP₀_cases, WeierstrassCurve.Affine.Point.map_some,
            WeierstrassCurve.Affine.Point.yCoord_some, yCoord_map_algHom] at hy
          exact hy
        rintro z (rfl | rfl)
        · rw [hσx_eq]; exact (a.val • Q₀).xCoord.property
        · rw [hσy_eq]; exact (a.val • Q₀).yCoord.property
      exact fun z hz ↦ (IntermediateField.adjoin_le_iff.mpr hσ_mem : L ≤ L.comap σ.toAlgHom) hz
    have _ : Normal K L := normal_intermediateField_of_gal_stable L hL_stable
    have _ : IsGalois K L := IsGalois.mk
    have hfinrank_le : Module.finrank K L ≤ p - 1 := by
      let χ : Gal(L/K) → (ZMod p)ˣ := fun τ ↦ by
        let σ : Gal(Ω/K) := AlgEquiv.liftNormal τ Ω
        let a := Classical.choose (hH_cyc _ (hH_inv σ P₀ hP₀H))
        have ha_spec := Classical.choose_spec (hH_cyc _ (hH_inv σ P₀ hP₀H))
        have ha_ne0 : a.val ≠ 0 := fun h0 ↦ by
          rw [h0, zero_smul] at ha_spec
          exact hP₀_ne ((Multiplicative.toAdd (W.modPGaloisRep K p σ)).injective
            (ha_spec.trans (map_zero _).symm))
        exact Units.mk0 (a.val : ZMod p) (by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha_ne0) a.isLt)
      have hχ_spec : ∀ τ : Gal(L/K),
          WeierstrassCurve.Affine.Point.map (W' := W.toAffine) τ.toAlgHom Q₀ =
            (χ τ : ZMod p).val • Q₀ := fun τ ↦ by
        let σ : Gal(Ω/K) := AlgEquiv.liftNormal τ Ω
        let a := Classical.choose (hH_cyc _ (hH_inv σ P₀ hP₀H))
        have ha_spec := Classical.choose_spec (hH_cyc _ (hH_inv σ P₀ hP₀H))
        rw [show (χ τ : ZMod p).val = a.val from ZMod.val_natCast_of_lt a.isLt]
        apply WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) L.val
        rw [map_nsmul, hQ₀_map, WeierstrassCurve.Affine.Point.map_map]
        have hcomp : L.val.comp τ.toAlgHom = σ.toAlgHom.comp L.val :=
          AlgHom.ext fun x ↦ (AlgEquiv.liftNormal_commutes τ Ω x).symm
        rw [hcomp, ← WeierstrassCurve.Affine.Point.map_map, hQ₀_map]
        exact (WeierstrassCurve.coe_modPGaloisRep_apply K W p σ P₀).symm.trans
          (congrArg Subtype.val ha_spec)
      have hχ_inj : Function.Injective χ := fun τ₁ τ₂ h ↦ by
        have hQeq : WeierstrassCurve.Affine.Point.map (W' := W.toAffine) τ₁.toAlgHom Q₀ =
            WeierstrassCurve.Affine.Point.map (W' := W.toAffine) τ₂.toAlgHom Q₀ := by
          rw [hχ_spec τ₁, hχ_spec τ₂, h]
        have hx_eq : τ₁ ⟨x₀, hx₀L⟩ = τ₂ ⟨x₀, hx₀L⟩ := by
          have hx := congrArg WeierstrassCurve.Affine.Point.xCoord hQeq
          rw [xCoord_map_algHom, xCoord_map_algHom] at hx
          simpa only [Q₀, WeierstrassCurve.Affine.Point.xCoord_some,
            AlgEquiv.toAlgHom_apply] using hx
        have hy_eq : τ₁ ⟨y₀, hy₀L⟩ = τ₂ ⟨y₀, hy₀L⟩ := by
          have hy := congrArg WeierstrassCurve.Affine.Point.yCoord hQeq
          rw [yCoord_map_algHom, yCoord_map_algHom] at hy
          simpa only [Q₀, WeierstrassCurve.Affine.Point.yCoord_some,
            AlgEquiv.toAlgHom_apply] using hy
        let E_eq : IntermediateField K Ω :=
          { carrier := {z : Ω | ∃ hz : z ∈ L, τ₁ ⟨z, hz⟩ = τ₂ ⟨z, hz⟩}
            add_mem' := fun {_ _} ⟨ha, hea⟩ ⟨hb, heb⟩ ↦ ⟨L.add_mem ha hb, by
              change τ₁ (⟨_, ha⟩ + ⟨_, hb⟩) = τ₂ (⟨_, ha⟩ + ⟨_, hb⟩)
              rw [map_add, map_add, hea, heb]⟩
            mul_mem' := fun {_ _} ⟨ha, hea⟩ ⟨hb, heb⟩ ↦ ⟨L.mul_mem ha hb, by
              change τ₁ (⟨_, ha⟩ * ⟨_, hb⟩) = τ₂ (⟨_, ha⟩ * ⟨_, hb⟩)
              rw [map_mul, map_mul, hea, heb]⟩
            inv_mem' := fun {_} ⟨ha, hea⟩ ↦ ⟨L.inv_mem ha, by
              change τ₁ (⟨_, ha⟩⁻¹) = τ₂ (⟨_, ha⟩⁻¹); rw [map_inv₀, map_inv₀, hea]⟩
            algebraMap_mem' := fun c ↦ ⟨L.algebraMap_mem c, by
              change τ₁ (algebraMap K L c) = τ₂ (algebraMap K L c); simp⟩ }
        have hle_eq : L ≤ E_eq := IntermediateField.adjoin_le_iff.mpr (by
          rintro z (rfl | rfl); exacts [⟨hx₀L, hx_eq⟩, ⟨hy₀L, hy_eq⟩])
        ext z; obtain ⟨_, hz⟩ := hle_eq z.property; exact congrArg Subtype.val hz
      have hle : Nat.card Gal(L/K) ≤ Nat.card (ZMod p)ˣ := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective χ hχ_inj
      rw [IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp] at hle
      exact hle
    let _ : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel K L
    let _ : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ : IsNonarchimedeanLocalField L := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    have _ : ValuativeExtension K L := TauCeti.algebraicExtension_valuativeExtension K L
    have hpsq_le : p ^ 2 - 1 ≤ Module.finrank K L :=
      psq_sub_one_le_finrank_of_supersingular_torsion (K := K) (L := L) hp hp_unif W hgood hss
        Q₀ hQ₀_ne hQ₀_tor
    have hcontra : p ^ 2 - 1 ≤ p - 1 := hpsq_le.trans hfinrank_le
    have h2 : 2 ≤ p := hp.two_le
    have hle_p : p ^ 2 ≤ p := by omega
    nlinarith

end PaperLib.NumberTheory
