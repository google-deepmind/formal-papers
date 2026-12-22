module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.NumericalSemigroup.SemigroupThetaSeries
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.NumberTheory.QSeries.WarnaarSums
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Eulerian Semigroup Theta Series, Charge Products, and Curve Point Counts

Building on the numerical semigroup gap set $\mathcal{G}_{a,b}$ and Huang's cone inequality for
$Q_{a,b}$ (*Res. Math. Sci.* **13** (2026), no. 2, Paper No. 44), this module develops the Eulerian
semigroup $q$-series $Z_{a,b}(q)$ both analytically on the open unit disk $\lVert q \rVert < 1$ in
$\mathbb{C}$ and formally in $\mathbb{Z}\llbracket X \rrbracket$, constructs the periodic
$(a, b)$-charge $r_{a,b}(i)$ and infinite product $P_{a,b}(q)$, defines the commuting nilpotent
matrix pair variety $M_n^{a,b}(F)$ and normalized orbital point count $P_{a,b}^{\mathrm{pt}}(F)$,
and records the canonical `Prop` formulations of the Huang–Jiang–Oblomkov point-count hypothesis and
$q$-series product conjecture (Huang, Jiang, and Oblomkov, *The Quot scheme of points on torus knot
singularities*, unpublished manuscript in preparation) under standard Lean axioms.

## Main declarations

- `AddSubmonoid.semigroupPochhammerProd`, `AddSubmonoid.semigroupThetaTerm`,
  `AddSubmonoid.semigroupThetaSeries`, `AddSubmonoid.summable_norm_semigroupThetaTerm`: Eulerian
  semigroup $q$-series $Z_{a,b}(q)$ and its absolute convergence on $\lVert q \rVert < 1$.
- `AddSubmonoid.formalQPochhammer`, `AddSubmonoid.formalQPochhammerInv`,
  `AddSubmonoid.semigroupThetaFormalTerm`, `AddSubmonoid.semigroupConeBoxFinset`,
  `AddSubmonoid.semigroupThetaPowerSeries`,
  `AddSubmonoid.coeff_semigroupThetaPowerSeries_eq_sum_of_le`: integral formal power series
  $\widehat{Z}_{a,b}(X) \in \mathbb{Z}\llbracket X \rrbracket$ and box stabilization.
- `AddSubmonoid.intModDist`, `AddSubmonoid.semigroupCharge`, `AddSubmonoid.semigroupChargeProduct`,
  `AddSubmonoid.hasProd_semigroupChargeProduct`, `AddSubmonoid.semigroupChargeProduct_ne_zero`:
  modular lattice distance, periodic $(a, b)$-charge, and nonvanishing product $P_{a,b}(q)$.
- `AddSubmonoid.CurveNilpotentPair`, `AddSubmonoid.curveOrbitalSeries`,
  `AddSubmonoid.normalizedCurvePointCount`: commuting nilpotent matrix pairs satisfying $X^a = Y^b$,
  orbital generating series, and normalized point counts.
- `AddSubmonoid.HuangJiangOblomkovPointCountHypothesisFor`,
  `AddSubmonoid.HuangJiangOblomkovPointCountHypothesis`,
  `AddSubmonoid.HuangJiangOblomkovConjectureAt`, `AddSubmonoid.HuangJiangOblomkovConjecture`,
  `AddSubmonoid.huangJiangOblomkovConjectureAt_one_left`: canonical point-count hypothesis (with
  universe-polymorphic finite-field transfer) and $q$-series product conjecture.

## References

* Kenny Lau, Ken Ono, *Modularity of Point Counts for the Curves $X^a=Y^b$: New
  Rogers--Ramanujan Identities*, arXiv:2608.05480 (2026) (source licensed under CC0 1.0).
-/

public section

namespace AddSubmonoid

/-! ### Analytic and formal Eulerian semigroup $q$-series -/

/-- Finite $q$-Pochhammer product factor
$\prod_{g \in \mathcal{G}_{a,b}} (q; q)_{n_g - n_{g - a - b}} /
\bigl((q; q)_{n_g - n_{g - a}} (q; q)_{n_g - n_{g - b}}\bigr)$ in the Eulerian semigroup
$q$-series. -/
noncomputable def semigroupPochhammerProd (a b : ℕ) (n : ℤ → ℕ) (q : ℂ) : ℂ :=
  ∏ g ∈ pairGapFinset a b,
    TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - ((a + b : ℕ) : ℤ))) /
      (TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (a : ℤ))) *
        TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (b : ℤ))))

theorem semigroupPochhammerProd_def (a b : ℕ) (n : ℤ → ℕ) (q : ℂ) :
    semigroupPochhammerProd a b n q =
      ∏ g ∈ pairGapFinset a b,
        TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - ((a + b : ℕ) : ℤ))) /
          (TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (a : ℤ))) *
            TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (b : ℤ)))) := by rfl

@[simp, grind =] theorem semigroupPochhammerProd_zero (a b : ℕ) (q : ℂ) :
    semigroupPochhammerProd a b 0 q = 1 := by
  simp [semigroupPochhammerProd_def, TauCeti.qPochhammer_zero]

@[simp, grind =] theorem semigroupPochhammerProd_zero_right (a b : ℕ) (n : ℤ → ℕ) :
    semigroupPochhammerProd a b n 0 = 1 := by
  simp [semigroupPochhammerProd_def, TauCeti.qPochhammer_zero_left]

@[simp, grind =] theorem semigroupPochhammerProd_one_left (b : ℕ) (n : ℤ → ℕ) (q : ℂ) :
    semigroupPochhammerProd 1 b n q = 1 := by
  simp [semigroupPochhammerProd_def]

/-- Summand of the Eulerian semigroup $q$-series $Z_{a,b}(q)$, supported on the monotone integer
cone `semigroupIntCone a b`. -/
noncomputable def semigroupThetaTerm (a b : ℕ) (q : ℂ) (n : ℤ → ℕ) : ℂ :=
  (semigroupIntCone a b).indicator
    (fun m ↦ q ^ (semigroupQuadForm a b (fun k ↦ (m k : ℤ))).toNat *
      semigroupPochhammerProd a b m q) n

theorem semigroupThetaTerm_def (a b : ℕ) (q : ℂ) (n : ℤ → ℕ) :
    semigroupThetaTerm a b q n =
      (semigroupIntCone a b).indicator
        (fun m ↦ q ^ (semigroupQuadForm a b (fun k ↦ (m k : ℤ))).toNat *
          semigroupPochhammerProd a b m q) n := by rfl

/-- Evaluation of `semigroupThetaTerm` on elements of `semigroupIntCone a b`. -/
theorem semigroupThetaTerm_of_mem {a b : ℕ} (q : ℂ) {n : ℤ → ℕ} (hn : n ∈ semigroupIntCone a b) :
    semigroupThetaTerm a b q n =
      q ^ (semigroupQuadForm a b (fun k ↦ (n k : ℤ))).toNat * semigroupPochhammerProd a b n q := by
  rw [semigroupThetaTerm_def, Set.indicator_of_mem hn]

/-- For coprime `a, b > 0` and `n ∈ semigroupIntCone a b`, `semigroupQuadForm` is nonnegative, so
the `toNat` exponent in `semigroupThetaTerm` agrees with integer `zpow`. -/
theorem semigroupThetaTerm_of_mem_zpow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (q : ℂ) {n : ℤ → ℕ} (hn : n ∈ semigroupIntCone a b) :
    semigroupThetaTerm a b q n =
      q ^ semigroupQuadForm a b (fun k ↦ (n k : ℤ)) * semigroupPochhammerProd a b n q := by
  rw [semigroupThetaTerm_of_mem q hn, ← zpow_natCast,
    Int.toNat_of_nonneg (semigroupQuadForm_nonneg_of_mem_semigroupIntCone ha hb hcop hn)]

@[simp, grind =] theorem semigroupThetaTerm_of_notMem {a b : ℕ} (q : ℂ) {n : ℤ → ℕ}
    (hn : n ∉ semigroupIntCone a b) : semigroupThetaTerm a b q n = 0 := by
  rw [semigroupThetaTerm_def, Set.indicator_of_notMem hn]

@[simp, grind =] theorem semigroupThetaTerm_zero (a b : ℕ) (q : ℂ) :
    semigroupThetaTerm a b q 0 = 1 := by
  rw [semigroupThetaTerm_of_mem q (zero_mem_semigroupIntCone a b),
    show (fun k : ℤ ↦ ((0 : ℤ → ℕ) k : ℤ)) = 0 from rfl, semigroupQuadForm_zero]
  simp

private lemma injective_restrictGap (a b : ℕ) :
    Function.Injective (fun (n : semigroupIntCone a b) (g : pairGapFinset a b) ↦
      n.val (g.val : ℤ)) := by
  intro n₁ n₂ heq
  ext k
  by_cases hmem : ∃ g ∈ pairGapFinset a b, k = (g : ℤ)
  · obtain ⟨g, hg, rfl⟩ := hmem
    exact congrFun heq ⟨g, hg⟩
  · push Not at hmem
    rw [(mem_semigroupIntCone_iff.mp n₁.property).1 k hmem,
        (mem_semigroupIntCone_iff.mp n₂.property).1 k hmem]

private lemma exists_semigroupPochhammerProd_bound (a b : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ → ℕ, ‖semigroupPochhammerProd a b n q‖ ≤ C := by
  have htend := TauCeti.tendsto_qPochhammer hq q
  have hL_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  obtain ⟨M₁, hM₁⟩ := htend.norm.bddAbove_range
  obtain ⟨M₂, hM₂⟩ := (htend.inv₀ hL_ne).norm.bddAbove_range
  set B : ℝ := max M₁ 1 * max M₂ 1 * max M₂ 1
  refine ⟨B ^ (pairGapFinset a b).card, pow_nonneg (by positivity) _, fun n ↦ ?_⟩
  rw [semigroupPochhammerProd_def]
  have hmul3 {x y z u v : ℝ} (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
      (hx : x ≤ u) (hy : y ≤ v) (hz : z ≤ v) : x * y * z ≤ u * v * v :=
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hx hy0).trans
      (mul_le_mul_of_nonneg_left hy hu0)) hz0).trans
      (mul_le_mul_of_nonneg_left hz (mul_nonneg hu0 hv0))
  have hprod : ∏ g ∈ pairGapFinset a b,
      ‖TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - ((a + b : ℕ) : ℤ))) /
        (TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (a : ℤ))) *
          TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (b : ℤ))))‖ ≤
      ∏ _ ∈ pairGapFinset a b, B := by
    gcongr with g
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, norm_mul, norm_mul]
    exact hmul3 (norm_nonneg _) (norm_nonneg _) (zero_le_one.trans (le_max_right _ _))
      (zero_le_one.trans (le_max_right _ _)) ((hM₁ ⟨_, rfl⟩).trans (le_max_left _ _))
      ((hM₂ ⟨_, rfl⟩).trans (le_max_left _ _)) ((hM₂ ⟨_, rfl⟩).trans (le_max_left _ _))
  exact (Finset.norm_prod_le _ _).trans (hprod.trans_eq (by simp))

/-- Absolute summability of `semigroupThetaTerm a b q` on the open unit disk `‖q‖ < 1` for coprime
`a, b > 0`. -/
theorem summable_norm_semigroupThetaTerm {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ → ℕ ↦ ‖semigroupThetaTerm a b q n‖ := by
  suffices hsub : Summable fun n : semigroupIntCone a b ↦ ‖semigroupThetaTerm a b q n.val‖ by
    refine (Subtype.coe_injective.summable_iff fun n hn ↦ ?_).mp hsub
    have hnot : n ∉ semigroupIntCone a b := by simpa using hn
    simp [hnot]
  set G := pairGapFinset a b
  set N := G.card
  obtain ⟨C, hC_nn, hC⟩ := exists_semigroupPochhammerProd_bound a b hq
  let e : Fin N ≃ G := G.equivFin.symm
  let ι : semigroupIntCone a b → (Fin N → ℕ) := fun n i ↦ n.val ((e i).val : ℤ)
  have hι_inj : Function.Injective ι := fun n₁ n₂ heq ↦
    injective_restrictGap a b (funext fun g ↦ by simpa [ι] using congrFun heq (e.symm g))
  set r : ℝ := max ‖q‖ (1 / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt hq (by norm_num)
  have hmaj : Summable fun n : semigroupIntCone a b ↦
      C * (r ^ (N ^ 3))⁻¹ * r ^ (∑ i : Fin N, ι n i) :=
    ((QSeries.WarnaarSums.summable_pi_fin_geom hr0.le hr1 N).comp_injective hι_inj).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  rw [semigroupThetaTerm_of_mem q n.property, norm_mul, norm_pow]
  set Q := semigroupQuadForm a b (fun k ↦ (n.val k : ℤ))
  have hQ_nn : 0 ≤ Q := semigroupQuadForm_nonneg_of_mem_semigroupIntCone ha hb hcop n.property
  have hsum_le : (∑ g ∈ G, n.val (g : ℤ)) ≤ Q.toNat + N ^ 3 := by
    rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
    · have hempty : G = ∅ := Finset.card_eq_zero.mp hN0
      rw [hempty, Finset.sum_empty]; exact Nat.zero_le _
    · have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have hcone := inv_card_sq_mul_sum_sq_le_semigroupQuadFormReal ha hb hcop
        (realCast_mem_semigroupConeReal n.property)
      have hQ_cast : semigroupQuadFormReal a b (fun k ↦ (n.val k : ℝ)) = (Q.toNat : ℝ) := by
        have h1 := semigroupQuadFormReal_intCast a b (fun k ↦ (n.val k : ℤ))
        simp only [Int.cast_natCast] at h1
        rw [h1, ← Int.cast_natCast, Int.toNat_of_nonneg hQ_nn]
      have hpt : ∀ g ∈ G, (n.val (g : ℤ) : ℝ) - (N : ℝ) ^ 2 ≤
          (n.val (g : ℤ) : ℝ) ^ 2 / (N : ℝ) ^ 2 := fun g _ ↦ by
        rw [le_div_iff₀ hN2_pos]
        nlinarith [sq_nonneg (2 * (n.val (g : ℤ) : ℝ) - (N : ℝ) ^ 2)]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_eq_of_equiv_fin G.equivFin,
        nsmul_eq_mul, ← Finset.sum_div, div_eq_inv_mul] at hs
      have hN3 : (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 := by ring
      have hcast : ((∑ g ∈ G, n.val (g : ℤ) : ℕ) : ℝ) ≤ ((Q.toNat + N ^ 3 : ℕ) : ℝ) := by
        push_cast; linarith [hs, hcone, hQ_cast]
      exact Nat.cast_le.mp hcast
  have hsum_eq : (∑ i : Fin N, ι n i) = ∑ g ∈ G, n.val (g : ℤ) :=
    (Equiv.sum_comp e fun g : G ↦ n.val (g.val : ℤ)).trans (Finset.sum_coe_sort G fun x ↦ n.val
        (x : ℤ))
  have hr_inv_nn : 0 ≤ (r ^ (N ^ 3))⁻¹ := inv_nonneg.mpr (pow_nonneg hr0.le _)
  have hq_pow : ‖q‖ ^ Q.toNat ≤ (r ^ (N ^ 3))⁻¹ * r ^ (∑ i : Fin N, ι n i) := by
    calc ‖q‖ ^ Q.toNat ≤ r ^ Q.toNat := pow_le_pow_left₀ (norm_nonneg q) (le_max_left _ _) _
      _ = (r ^ (N ^ 3))⁻¹ * r ^ (Q.toNat + N ^ 3) := by
          rw [pow_add, mul_comm (r ^ Q.toNat), inv_mul_cancel_left₀ (pow_ne_zero _ hr0.ne')]
      _ ≤ (r ^ (N ^ 3))⁻¹ * r ^ (∑ i : Fin N, ι n i) := by
          rw [hsum_eq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hsum_le) hr_inv_nn
  have hP_le := hC n.val
  calc ‖q‖ ^ Q.toNat * ‖semigroupPochhammerProd a b n.val q‖
      ≤ ((r ^ (N ^ 3))⁻¹ * r ^ (∑ i : Fin N, ι n i)) * C := by gcongr
    _ = C * (r ^ (N ^ 3))⁻¹ * r ^ (∑ i : Fin N, ι n i) := by ring

/-- Summability of `semigroupThetaTerm a b q` in `ℂ` for coprime `a, b > 0` and `‖q‖ < 1`. -/
theorem summable_semigroupThetaTerm {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (semigroupThetaTerm a b q) :=
  (summable_norm_semigroupThetaTerm ha hb hcop hq).of_norm

/-- The Eulerian semigroup $q$-series $Z_{a,b}(q) = \sum_{n} T_{a,b}(q; n)$. -/
noncomputable def semigroupThetaSeries (a b : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℤ → ℕ, semigroupThetaTerm a b q n

theorem semigroupThetaSeries_def (a b : ℕ) (q : ℂ) :
    semigroupThetaSeries a b q = ∑' n : ℤ → ℕ, semigroupThetaTerm a b q n := by rfl

/-- Subtype representation of `semigroupThetaSeries` over `semigroupIntCone a b`. -/
theorem semigroupThetaSeries_eq_tsum_subtype (a b : ℕ) (q : ℂ) :
    semigroupThetaSeries a b q =
      ∑' n : semigroupIntCone a b,
        q ^ (semigroupQuadForm a b (fun k ↦ (n.val k : ℤ))).toNat *
          semigroupPochhammerProd a b n.val q := by
  simpa [semigroupThetaSeries_def, semigroupThetaTerm_def] using
    (tsum_subtype (semigroupIntCone a b) fun m : ℤ → ℕ ↦
      q ^ (semigroupQuadForm a b (fun k ↦ (m k : ℤ))).toNat *
        semigroupPochhammerProd a b m q).symm

/-- At $q = 0$, the Eulerian semigroup $q$-series evaluates to $1$ for coprime $a, b > 0$. -/
theorem semigroupThetaSeries_zero_right {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) : semigroupThetaSeries a b 0 = 1 := by
  rw [semigroupThetaSeries_def, tsum_eq_single 0]
  · exact semigroupThetaTerm_zero a b 0
  · intro n hn_ne
    by_cases hn : n ∈ semigroupIntCone a b
    · rw [semigroupThetaTerm_of_mem 0 hn]
      have hex : ∃ g ∈ pairGapFinset a b, 0 < n (g : ℤ) := by
        by_contra! hall
        apply hn_ne; ext k
        by_cases hmem : ∃ g ∈ pairGapFinset a b, k = (g : ℤ)
        · obtain ⟨g, hg, rfl⟩ := hmem; exact Nat.le_zero.mp (hall g hg)
        · push Not at hmem; exact (mem_semigroupIntCone_iff.mp hn).1 k hmem
      obtain ⟨g, hg, hg_pos⟩ := hex
      have hcard_pos : (0 : ℝ) < ((pairGapFinset a b).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
      have hsup_ge : (1 : ℝ) ≤ semigroupSupNorm a b (fun k ↦ (n k : ℝ)) :=
        (by exact_mod_cast hg_pos : (1 : ℝ) ≤ (n (g : ℤ) : ℝ)).trans
          (le_semigroupSupNorm (fun k ↦ (n k : ℝ)) hg)
      have hcone := inv_card_mul_supNorm_sq_le_semigroupQuadFormReal ha hb hcop
        (realCast_mem_semigroupConeReal hn)
      have hQ_pos_real : 0 < semigroupQuadFormReal a b (fun k ↦ (n k : ℝ)) := by
        have hsq : (1 : ℝ) ≤ (semigroupSupNorm a b (fun k ↦ (n k : ℝ))) ^ 2 := by
          nlinarith [semigroupSupNorm_nonneg a b (fun k ↦ (n k : ℝ))]
        exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hcard_pos) (by linarith)) hcone
      have hQ_pos : 0 < semigroupQuadForm a b (fun k ↦ (n k : ℤ)) := by
        have h1 := semigroupQuadFormReal_intCast a b (fun k ↦ (n k : ℤ))
        simp only [Int.cast_natCast] at h1
        rw [h1] at hQ_pos_real; exact_mod_cast hQ_pos_real
      simp [zero_pow (by omega : (semigroupQuadForm a b (fun k ↦ (n k : ℤ))).toNat ≠ 0)]
    · exact semigroupThetaTerm_of_notMem 0 hn

/-- When $a = 1$, $\mathcal{G}_{1,b} = \emptyset$ and $Z_{1,b}(q) = 1$ for every
$q \in \mathbb{C}$. -/
@[simp, grind =] theorem semigroupThetaSeries_one_left (b : ℕ) (q : ℂ) :
    semigroupThetaSeries 1 b q = 1 := by
  rw [semigroupThetaSeries_def, tsum_eq_single 0]
  · exact semigroupThetaTerm_zero 1 b q
  · intro n hn_ne
    refine semigroupThetaTerm_of_notMem q fun hn ↦ hn_ne ?_
    ext k; exact (mem_semigroupIntCone_iff.mp hn).1 k (by simp)

/-- Formal $q$-Pochhammer factor $\prod_{k = 0}^{m - 1} (1 - X^{k + 1})$ in `PowerSeries ℤ`. -/
noncomputable def formalQPochhammer (m : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range m, (1 - PowerSeries.X ^ (k + 1))

theorem formalQPochhammer_def (m : ℕ) :
    formalQPochhammer m = ∏ k ∈ Finset.range m, (1 - PowerSeries.X ^ (k + 1)) := by rfl

@[simp, grind =] theorem formalQPochhammer_zero : formalQPochhammer 0 = 1 := by
  simp [formalQPochhammer_def]

@[simp, grind =] theorem constantCoeff_formalQPochhammer (m : ℕ) :
    PowerSeries.constantCoeff (formalQPochhammer m) = 1 := by
  rw [formalQPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun k _ ↦ by simp

/-- Every `formalQPochhammer m` has constant coefficient `1` and is therefore invertible in
`PowerSeries ℤ`. -/
theorem isUnit_formalQPochhammer (m : ℕ) : IsUnit (formalQPochhammer m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_formalQPochhammer]
  exact isUnit_one

/-- Multiplicative inverse of `formalQPochhammer m` in `PowerSeries ℤ`. -/
noncomputable def formalQPochhammerInv (m : ℕ) : PowerSeries ℤ :=
  ↑((isUnit_formalQPochhammer m).unit⁻¹)

@[simp, grind =] theorem formalQPochhammer_mul_inv (m : ℕ) :
    formalQPochhammer m * formalQPochhammerInv m = 1 :=
  (isUnit_formalQPochhammer m).mul_val_inv

@[simp, grind =] theorem formalQPochhammerInv_zero : formalQPochhammerInv 0 = 1 := by
  simpa using formalQPochhammer_mul_inv 0

/-- Formal power series summand $\widehat{T}_{a,b}(n) \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def semigroupThetaFormalTerm (a b : ℕ) (n : ℤ → ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ (semigroupQuadForm a b (fun k ↦ (n k : ℤ))).toNat *
    ∏ g ∈ pairGapFinset a b,
      formalQPochhammer (n (g : ℤ) - n ((g : ℤ) - ((a + b : ℕ) : ℤ))) *
        formalQPochhammerInv (n (g : ℤ) - n ((g : ℤ) - (a : ℤ))) *
        formalQPochhammerInv (n (g : ℤ) - n ((g : ℤ) - (b : ℤ)))

theorem semigroupThetaFormalTerm_def (a b : ℕ) (n : ℤ → ℕ) :
    semigroupThetaFormalTerm a b n =
      PowerSeries.X ^ (semigroupQuadForm a b (fun k ↦ (n k : ℤ))).toNat *
        ∏ g ∈ pairGapFinset a b,
          formalQPochhammer (n (g : ℤ) - n ((g : ℤ) - ((a + b : ℕ) : ℤ))) *
            formalQPochhammerInv (n (g : ℤ) - n ((g : ℤ) - (a : ℤ))) *
            formalQPochhammerInv (n (g : ℤ) - n ((g : ℤ) - (b : ℤ))) := by rfl

@[simp, grind =] theorem semigroupThetaFormalTerm_zero (a b : ℕ) :
    semigroupThetaFormalTerm a b 0 = 1 := by
  rw [semigroupThetaFormalTerm_def,
    show (fun k : ℤ ↦ ((0 : ℤ → ℕ) k : ℤ)) = 0 from rfl, semigroupQuadForm_zero]
  simp

private lemma finite_semigroupConeBox (a b B : ℕ) :
    ({n ∈ semigroupIntCone a b | ∀ g ∈ pairGapFinset a b, n (g : ℤ) ≤ B} : Set (ℤ → ℕ)).Finite := by
  let S : Set (ℤ → ℕ) := {n ∈ semigroupIntCone a b | ∀ g ∈ pairGapFinset a b, n (g : ℤ) ≤ B}
  let toBox : S → (pairGapFinset a b → Fin (B + 1)) := fun n g ↦
    ⟨n.val (g.val : ℤ), Nat.lt_succ_of_le (n.property.2 g.val g.property)⟩
  have hinj : Function.Injective toBox := fun n₁ n₂ heq ↦ Subtype.ext <|
    congrArg (Subtype.val : semigroupIntCone a b → (ℤ → ℕ)) <|
      @injective_restrictGap a b ⟨n₁.val, n₁.property.1⟩ ⟨n₂.val, n₂.property.1⟩
        (funext fun g ↦ congrArg Fin.val (congrFun heq g))
  exact @Set.toFinite _ S (Finite.of_injective toBox hinj)

/-- Finite truncation box $\{n \in \mathcal{C}_{a,b}^{\mathbb{Z}} : \forall g \in \mathcal{G}_{a,b},
n_g \le B\}$. -/
noncomputable def semigroupConeBoxFinset (a b B : ℕ) : Finset (ℤ → ℕ) :=
  (finite_semigroupConeBox a b B).toFinset

@[simp, grind =] theorem mem_semigroupConeBoxFinset {a b B : ℕ} {n : ℤ → ℕ} :
    n ∈ semigroupConeBoxFinset a b B ↔
      n ∈ semigroupIntCone a b ∧ ∀ g ∈ pairGapFinset a b, n (g : ℤ) ≤ B := by
  simp [semigroupConeBoxFinset]

private lemma semigroupConeBoxFinset_zero (a b : ℕ) : semigroupConeBoxFinset a b 0 = {0} := by
  ext n
  simp only [mem_semigroupConeBoxFinset, Finset.mem_singleton]
  refine ⟨fun hn ↦ ?_, fun h ↦ by subst h; exact ⟨zero_mem_semigroupIntCone a b, by simp⟩⟩
  ext k
  by_cases hmem : ∃ g ∈ pairGapFinset a b, k = (g : ℤ)
  · obtain ⟨g, hg, rfl⟩ := hmem; exact Nat.le_zero.mp (hn.2 g hg)
  · push Not at hmem; exact (mem_semigroupIntCone_iff.mp hn.1).1 k hmem

/-- The formal Eulerian semigroup power series $\widehat{Z}_{a,b}(X) \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def semigroupThetaPowerSeries (a b : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d ↦
    ∑ n ∈ semigroupConeBoxFinset a b (d * (pairGapFinset a b).card),
      PowerSeries.coeff d (semigroupThetaFormalTerm a b n)

/-- Degree-`d` coefficient formula for `semigroupThetaPowerSeries a b`. -/
theorem coeff_semigroupThetaPowerSeries (a b d : ℕ) :
    PowerSeries.coeff d (semigroupThetaPowerSeries a b) =
      ∑ n ∈ semigroupConeBoxFinset a b (d * (pairGapFinset a b).card),
        PowerSeries.coeff d (semigroupThetaFormalTerm a b n) := by
  simp [semigroupThetaPowerSeries]

/-- Stabilization of the degree-`d` coefficient of `semigroupThetaPowerSeries a b` for every box
cutoff `B ≥ d * (pairGapFinset a b).card` when `a, b > 0` are coprime. -/
theorem coeff_semigroupThetaPowerSeries_eq_sum_of_le {a b d B : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (hB : d * (pairGapFinset a b).card ≤ B) :
    PowerSeries.coeff d (semigroupThetaPowerSeries a b) =
      ∑ n ∈ semigroupConeBoxFinset a b B,
        PowerSeries.coeff d (semigroupThetaFormalTerm a b n) := by
  rw [coeff_semigroupThetaPowerSeries]
  refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hnB hnd ↦ ?_)
  · rw [mem_semigroupConeBoxFinset] at hn ⊢
    exact ⟨hn.1, fun g hg ↦ (hn.2 g hg).trans hB⟩
  · rw [mem_semigroupConeBoxFinset] at hnB hnd
    have hnot_all : ¬ ∀ g ∈ pairGapFinset a b, n (g : ℤ) ≤ d * (pairGapFinset a b).card :=
      fun hall ↦ hnd ⟨hnB.1, hall⟩
    push Not at hnot_all
    obtain ⟨g, hg, hgt⟩ := hnot_all
    set N := (pairGapFinset a b).card
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
    have hsup_ge : ((d * N + 1 : ℕ) : ℝ) ≤ semigroupSupNorm a b (fun k ↦ (n k : ℝ)) :=
      (by exact_mod_cast hgt : ((d * N + 1 : ℕ) : ℝ) ≤ (n (g : ℤ) : ℝ)).trans
        (le_semigroupSupNorm (fun k ↦ (n k : ℝ)) hg)
    have hcone := inv_card_mul_supNorm_sq_le_semigroupQuadFormReal ha hb hcop
      (realCast_mem_semigroupConeReal hnB.1)
    have hQ_gt_real : (d : ℝ) < semigroupQuadFormReal a b (fun k ↦ (n k : ℝ)) := by
      have hsq : (((d * N + 1 : ℕ) : ℝ)) ^ 2 ≤ (semigroupSupNorm a b (fun k ↦ (n k : ℝ))) ^ 2 := by
        nlinarith [semigroupSupNorm_nonneg a b (fun k ↦ (n k : ℝ))]
      have hstrict : (d : ℝ) < ((N : ℝ))⁻¹ * (((d * N + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [lt_inv_mul_iff₀ hN_pos]; push_cast
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
        have hd_ge : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) * (N : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · simp
          · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
            exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
        nlinarith
      exact lt_of_lt_of_le hstrict
        ((mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hN_pos.le)).trans hcone)
    have hQ_gt : (d : ℤ) < semigroupQuadForm a b (fun k ↦ (n k : ℤ)) := by
      have h1 := semigroupQuadFormReal_intCast a b (fun k ↦ (n k : ℤ))
      simp only [Int.cast_natCast] at h1
      rw [h1] at hQ_gt_real; exact_mod_cast hQ_gt_real
    rw [semigroupThetaFormalTerm_def, PowerSeries.coeff_X_pow_mul']
    simp [Nat.not_le.mpr (by omega : d < (semigroupQuadForm a b (fun k ↦ (n k : ℤ))).toNat)]

@[simp, grind =] theorem constantCoeff_semigroupThetaPowerSeries (a b : ℕ) :
    PowerSeries.constantCoeff (semigroupThetaPowerSeries a b) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_semigroupThetaPowerSeries, zero_mul,
    semigroupConeBoxFinset_zero, Finset.sum_singleton, semigroupThetaFormalTerm_zero]
  simp

@[simp, grind =] theorem semigroupThetaPowerSeries_one_left (b : ℕ) :
    semigroupThetaPowerSeries 1 b = 1 := by
  ext d
  rw [coeff_semigroupThetaPowerSeries, pairGapFinset_one_left, Finset.card_empty, mul_zero,
    semigroupConeBoxFinset_zero, Finset.sum_singleton, semigroupThetaFormalTerm_zero]

/-! ### Modular lattice distance, $(a, b)$-charge, and product series -/

/-- Distance from an integer `m` to the lattice `L • ℤ` (`m.natAbs` when `L = 0`). -/
def intModDist (m : ℤ) (L : ℕ) : ℕ :=
  if L = 0 then m.natAbs else min (m % (L : ℤ)).toNat ((L : ℤ) - m % (L : ℤ)).toNat

theorem intModDist_def (m : ℤ) (L : ℕ) :
    intModDist m L =
      if L = 0 then m.natAbs else min (m % (L : ℤ)).toNat ((L : ℤ) - m % (L : ℤ)).toNat := by rfl

@[simp, grind =] theorem intModDist_zero_left (L : ℕ) : intModDist 0 L = 0 := by
  rw [intModDist_def]; split_ifs <;> simp

/-- Variational characterization of `intModDist m L` as $\min_{t \in \mathbb{Z}} |m - L t|$. -/
theorem exists_abs_sub_mul_eq_intModDist (m : ℤ) (L : ℕ) :
    (∃ t : ℤ, |m - (L : ℤ) * t| = (intModDist m L : ℤ)) ∧
      ∀ t : ℤ, (intModDist m L : ℤ) ≤ |m - (L : ℤ) * t| := by
  by_cases hL : L = 0
  · subst hL; simp [intModDist_def]
  · have hL_pos : (0 : ℤ) < (L : ℤ) := by positivity
    set r := m % (L : ℤ)
    set q := m / (L : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg m hL_pos.ne'
    have hrL : r < (L : ℤ) := Int.emod_lt_of_pos m hL_pos
    have hmq : m = (L : ℤ) * q + r := (Int.mul_ediv_add_emod m (L : ℤ)).symm
    have hval : (intModDist m L : ℤ) = min r ((L : ℤ) - r) := by
      rw [intModDist_def, ite_eq_right_iff.mpr fun h ↦ absurd h hL, Nat.cast_min,
        Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg (by omega)]
    rw [hval]
    refine ⟨?_, fun t ↦ ?_⟩
    · by_cases hle : r ≤ (L : ℤ) - r
      · exact ⟨q, by rw [min_eq_left hle, show m - (L : ℤ) * q = r by linarith, abs_of_nonneg hr0]⟩
      · refine ⟨q + 1, ?_⟩
        rw [min_eq_right (le_of_not_ge hle), show m - (L : ℤ) * (q + 1) = -(L - r) by linarith,
          abs_neg, abs_of_nonneg (by omega)]
    · rw [show m - (L : ℤ) * t = (L : ℤ) * (q - t) + r by linarith]
      set k := q - t
      by_cases hk0 : k = 0
      · rw [hk0, mul_zero, zero_add, abs_of_nonneg hr0]; exact min_le_left _ _
      · by_cases hk1 : k = -1
        · rw [hk1, show (L : ℤ) * (-1) + r = -(L - r) by ring, abs_neg, abs_of_nonneg (by omega)]
          exact min_le_right _ _
        · by_cases hk_pos : 1 ≤ k
          · have hge : (L : ℤ) ≤ (L : ℤ) * k + r := by nlinarith
            rw [abs_of_nonneg (by omega)]; exact (min_le_right _ _).trans (by omega)
          · have hle : (L : ℤ) * k + r ≤ -(L : ℤ) - 1 := by nlinarith [show k ≤ -2 by omega]
            rw [abs_of_neg (by omega)]; exact (min_le_left _ _).trans (by omega)

/-- Periodicity of `intModDist` under translation by integer multiples of `L`. -/
theorem intModDist_add_mul_natCast (m k : ℤ) (L : ℕ) :
    intModDist (m + k * (L : ℤ)) L = intModDist m L := by
  obtain ⟨⟨t₁, ht₁⟩, hle₁⟩ := exists_abs_sub_mul_eq_intModDist (m + k * L) L
  obtain ⟨⟨t₂, ht₂⟩, hle₂⟩ := exists_abs_sub_mul_eq_intModDist m L
  have h1 : (intModDist (m + k * L) L : ℤ) ≤ (intModDist m L : ℤ) :=
    (hle₁ (t₂ + k)).trans_eq <| (congrArg abs (by ring)).trans ht₂
  have h2 : (intModDist m L : ℤ) ≤ (intModDist (m + k * L) L : ℤ) :=
    (hle₂ (t₁ - k)).trans_eq <| (congrArg abs (by ring)).trans ht₁
  exact Nat.cast_injective (le_antisymm h1 h2)

/-- Periodicity of `intModDist` under translation by `L`. -/
@[simp, grind =] theorem intModDist_add_natCast (m : ℤ) (L : ℕ) :
    intModDist (m + (L : ℤ)) L = intModDist m L := by
  simpa using intModDist_add_mul_natCast m 1 L

/-- Evenness of `intModDist`. -/
@[simp, grind =] theorem intModDist_neg (m : ℤ) (L : ℕ) : intModDist (-m) L = intModDist m L := by
  obtain ⟨⟨t₁, ht₁⟩, hle₁⟩ := exists_abs_sub_mul_eq_intModDist (-m) L
  obtain ⟨⟨t₂, ht₂⟩, hle₂⟩ := exists_abs_sub_mul_eq_intModDist m L
  have h1 : (intModDist (-m) L : ℤ) ≤ (intModDist m L : ℤ) :=
    (hle₁ (-t₂)).trans_eq <|
      (congrArg abs (by ring : -m - (L : ℤ) * (-t₂) = -(m - (L : ℤ) * t₂))).trans
        (abs_neg _ |>.trans ht₂)
  have h2 : (intModDist m L : ℤ) ≤ (intModDist (-m) L : ℤ) :=
    (hle₂ (-t₁)).trans_eq <|
      (congrArg abs (by ring : m - (L : ℤ) * (-t₁) = -(-m - (L : ℤ) * t₁))).trans
        (abs_neg _ |>.trans ht₁)
  exact Nat.cast_injective (le_antisymm h1 h2)

/-- `intModDist m L = 0` if and only if `(L : ℤ) ∣ m`. -/
@[simp, grind =] theorem intModDist_eq_zero_iff {m : ℤ} {L : ℕ} :
    intModDist m L = 0 ↔ (L : ℤ) ∣ m := by
  obtain ⟨⟨t, ht⟩, hle⟩ := exists_abs_sub_mul_eq_intModDist m L
  refine ⟨fun h0 ↦ ⟨t, ?_⟩, ?_⟩
  · rw [h0, Nat.cast_zero, abs_eq_zero, sub_eq_zero] at ht; exact ht
  · rintro ⟨k, rfl⟩
    have h0 : (intModDist ((L : ℤ) * k) L : ℤ) ≤ 0 := by simpa using hle k
    omega

/-- The periodic $(a, b)$-charge sequence
$r_{a,b}(i) = \min(\min(a, b), \mathrm{dist}(a i, (a + b)\mathbb{Z})) - 1 +
\mathbf{1}_{(a + b) \mid i}$. -/
def semigroupCharge (a b : ℕ) (i : ℤ) : ℤ :=
  min (min (a : ℤ) (b : ℤ)) (intModDist ((a : ℤ) * i) (a + b)) - 1 +
    if ((a + b : ℕ) : ℤ) ∣ i then 1 else 0

theorem semigroupCharge_def (a b : ℕ) (i : ℤ) :
    semigroupCharge a b i =
      min (min (a : ℤ) (b : ℤ)) (intModDist ((a : ℤ) * i) (a + b)) - 1 +
        if ((a + b : ℕ) : ℤ) ∣ i then 1 else 0 := by rfl

/-- Periodicity of `semigroupCharge a b` modulo `a + b`. -/
theorem semigroupCharge_periodic (a b : ℕ) (i : ℤ) :
    semigroupCharge a b (i + ((a + b : ℕ) : ℤ)) = semigroupCharge a b i := by
  rw [semigroupCharge_def, semigroupCharge_def,
    show (a : ℤ) * (i + ((a + b : ℕ) : ℤ)) = (a : ℤ) * i + (a : ℤ) * ((a + b : ℕ) : ℤ) by ring,
    intModDist_add_mul_natCast]
  simp only [dvd_add_self_right]

/-- Evenness of `semigroupCharge a b`. -/
@[simp, grind =] theorem semigroupCharge_neg (a b : ℕ) (i : ℤ) :
    semigroupCharge a b (-i) = semigroupCharge a b i := by
  rw [semigroupCharge_def, semigroupCharge_def, mul_neg, intModDist_neg]
  simp only [dvd_neg]

@[simp, grind =] theorem semigroupCharge_zero (a b : ℕ) : semigroupCharge a b 0 = 0 := by
  rw [semigroupCharge_def, mul_zero, intModDist_zero_left, Nat.cast_zero,
    min_eq_right (le_min (Nat.cast_nonneg a) (Nat.cast_nonneg b))]
  simp

/-- Upper bound `semigroupCharge a b i ≤ min a b`. -/
theorem semigroupCharge_le_min (a b : ℕ) (i : ℤ) :
    semigroupCharge a b i ≤ min (a : ℤ) (b : ℤ) := by
  rw [semigroupCharge_def]
  have h1 := min_le_left (min (a : ℤ) (b : ℤ)) (intModDist ((a : ℤ) * i) (a + b))
  split_ifs <;> omega

/-- Lower bound `-1 ≤ semigroupCharge a b i` for all `a, b : ℕ` and `i : ℤ`. -/
theorem neg_one_le_semigroupCharge (a b : ℕ) (i : ℤ) : -1 ≤ semigroupCharge a b i := by
  rw [semigroupCharge_def]
  have h0 : (0 : ℤ) ≤ min (min (a : ℤ) (b : ℤ)) (intModDist ((a : ℤ) * i) (a + b)) :=
    le_min (le_min (Nat.cast_nonneg a) (Nat.cast_nonneg b)) (Nat.cast_nonneg _)
  split_ifs <;> omega

/-- For coprime `a, b ≥ 1`, the charge `semigroupCharge a b i` is nonnegative for all `i : ℤ`. -/
theorem semigroupCharge_nonneg {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b)
    (i : ℤ) : 0 ≤ semigroupCharge a b i := by
  rw [semigroupCharge_def]
  split_ifs with hdvd
  · have h0 : (0 : ℤ) ≤ min (min (a : ℤ) (b : ℤ)) (intModDist ((a : ℤ) * i) (a + b)) :=
      le_min (le_min (Nat.cast_nonneg a) (Nat.cast_nonneg b)) (Nat.cast_nonneg _)
    omega
  · have hdist_ne : intModDist ((a : ℤ) * i) (a + b) ≠ 0 := by
      rw [ne_eq, intModDist_eq_zero_iff]
      intro hmul_dvd
      have hgcd : Int.gcd ((a + b : ℕ) : ℤ) (a : ℤ) = 1 := by
        simpa [Int.gcd_natCast_natCast] using Nat.coprime_add_self_left.mpr hcop.symm
      exact hdvd (Int.dvd_of_dvd_mul_right_of_gcd_one hmul_dvd hgcd)
    have h1 : (1 : ℤ) ≤ min (min (a : ℤ) (b : ℤ)) (intModDist ((a : ℤ) * i) (a + b)) :=
      le_min (le_min (by exact_mod_cast ha) (by exact_mod_cast hb)) (by omega)
    omega

/-- Degenerate charge vanishing: for `1 ≤ b`, `semigroupCharge 1 b i = 0` for all `i : ℤ`. -/
@[simp, grind =] theorem semigroupCharge_one_left {b : ℕ} (hb : 1 ≤ b) (i : ℤ) :
    semigroupCharge 1 b i = 0 := by
  rw [semigroupCharge_def, Nat.cast_one, one_mul, min_eq_left (by exact_mod_cast hb : (1 : ℤ) ≤ b)]
  split_ifs with hdvd
  · simp [intModDist_eq_zero_iff.mpr hdvd]
  · have hd_ne : intModDist i (1 + b) ≠ 0 := mt intModDist_eq_zero_iff.mp hdvd
    rw [min_eq_left (by omega : (1 : ℤ) ≤ intModDist i (1 + b))]; omega

/-- Infinite product $P_{a,b}(q) = \prod_{i = 0}^\infty (1 - q^{i + 1})^{-r_{a,b}(i + 1)}$. -/
noncomputable def semigroupChargeProduct (a b : ℕ) (q : ℂ) : ℂ :=
  ∏' i : ℕ, (1 - q ^ (i + 1)) ^ (-semigroupCharge a b (i + 1))

theorem semigroupChargeProduct_def (a b : ℕ) (q : ℂ) :
    semigroupChargeProduct a b q =
      ∏' i : ℕ, (1 - q ^ (i + 1)) ^ (-semigroupCharge a b (i + 1)) := by rfl

private lemma norm_one_sub_pow_sub_one_le_pred {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∀ k : ℕ, ‖(1 - w) ^ k - 1‖ ≤ ((2 : ℝ) ^ k - 1) * ‖w‖
  | 0 => by simp
  | k + 1 => by
    have h1w : ‖1 - w‖ ≤ 2 := (norm_sub_le 1 w).trans (by rw [norm_one]; linarith)
    rw [show (1 - w) ^ (k + 1) - 1 = ((1 - w) ^ k - 1) * (1 - w) - w by ring]
    have htri : ‖((1 - w) ^ k - 1) * (1 - w) - w‖ ≤ ‖(1 - w) ^ k - 1‖ * ‖1 - w‖ + ‖w‖ := by
      simpa only [norm_mul] using norm_sub_le (((1 - w) ^ k - 1) * (1 - w)) w
    have ih := norm_one_sub_pow_sub_one_le_pred hw k
    have hnn : 0 ≤ ((2 : ℝ) ^ k - 1) * ‖w‖ :=
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (norm_nonneg w)
    have hmul : ‖(1 - w) ^ k - 1‖ * ‖1 - w‖ ≤ (((2 : ℝ) ^ k - 1) * ‖w‖) * 2 := by gcongr
    linarith [show (((2 : ℝ) ^ k - 1) * ‖w‖) * 2 + ‖w‖ = ((2 : ℝ) ^ (k + 1) - 1) * ‖w‖ by ring]

private lemma norm_one_sub_pow_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖(1 - w) ^ k - 1‖ ≤ (2 : ℝ) ^ k * ‖w‖ :=
  (norm_one_sub_pow_sub_one_le_pred hw k).trans (by linarith [norm_nonneg w])

private lemma summable_norm_chargeFactor_sub_one (a b : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun i : ℕ ↦ ‖(1 - q ^ (i + 1)) ^ (-semigroupCharge a b (i + 1)) - 1‖ := by
  set M : ℕ := min a b
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  set K : ℝ := max 1 ((2 : ℝ) ^ M / (1 - ‖q‖) ^ M)
  have hgeom : Summable fun i : ℕ ↦ K * ‖q ^ (i + 1) * (1 : ℂ)‖ :=
    (TauCeti.summable_norm_pow_succ_mul hq (1 : ℂ)).mul_left K
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hgeom
  rw [mul_one]
  set w : ℂ := q ^ (i + 1)
  have hwq : ‖w‖ ≤ ‖q‖ := by
    simpa [w, norm_pow] using pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero i)
  have hw1 : ‖w‖ ≤ 1 := hwq.trans hq.le
  have h1w_ge : 1 - ‖q‖ ≤ ‖1 - w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at htri; linarith
  set r := semigroupCharge a b (i + 1)
  have hr_lo : -1 ≤ r := neg_one_le_semigroupCharge a b (i + 1)
  have hr_hi : r ≤ (M : ℤ) := by simpa [M, Nat.cast_min] using semigroupCharge_le_min a b (i + 1)
  by_cases hr_neg : r < 0
  · rw [show r = -1 by omega, neg_neg, zpow_one, show 1 - w - 1 = -w by ring, norm_neg]
    exact le_mul_of_one_le_left (norm_nonneg w) (le_max_left _ _)
  · push Not at hr_neg
    set k := r.toNat
    have hk_eq : (k : ℤ) = r := Int.toNat_of_nonneg hr_neg
    have hk_le : k ≤ M := by omega
    rw [← hk_eq, zpow_neg, zpow_natCast]
    have hpow_ne : (1 - w) ^ k ≠ 0 := pow_ne_zero k fun h0 ↦ by
      have : ‖(1 - w : ℂ)‖ = 0 := by simp [h0]
      linarith
    have hinv_eq : ((1 - w) ^ k)⁻¹ - 1 = -(((1 - w) ^ k - 1) / (1 - w) ^ k) := by
      field_simp [hpow_ne]; ring
    rw [hinv_eq, norm_neg, norm_div, norm_pow]
    have hnum : ‖(1 - w) ^ k - 1‖ ≤ (2 : ℝ) ^ M * ‖w‖ :=
      (norm_one_sub_pow_sub_one_le hw1 k).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk_le) (norm_nonneg w))
    have hden : (1 - ‖q‖) ^ M ≤ ‖1 - w‖ ^ k :=
      (pow_le_pow_of_le_one h1q.le (sub_le_self 1 (norm_nonneg q)) hk_le).trans
        (pow_le_pow_left₀ h1q.le h1w_ge k)
    calc ‖(1 - w) ^ k - 1‖ / ‖1 - w‖ ^ k
        ≤ ((2 : ℝ) ^ M * ‖w‖) / (1 - ‖q‖) ^ M :=
          div_le_div₀ (by positivity) hnum (pow_pos h1q M) hden
      _ = ((2 : ℝ) ^ M / (1 - ‖q‖) ^ M) * ‖w‖ := by ring
      _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)

/-- Convergence of the infinite product defining `semigroupChargeProduct a b q` on `‖q‖ < 1`. -/
theorem hasProd_semigroupChargeProduct (a b : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun i : ℕ ↦ (1 - q ^ (i + 1)) ^ (-semigroupCharge a b (i + 1)))
      (semigroupChargeProduct a b q) := by
  have hmult : Multipliable fun i : ℕ ↦
      1 + ((1 - q ^ (i + 1)) ^ (-semigroupCharge a b (i + 1)) - 1) :=
    multipliable_one_add_of_summable (summable_norm_chargeFactor_sub_one a b hq)
  exact (by simpa only [add_sub_cancel] using hmult :
    Multipliable fun i : ℕ ↦ (1 - q ^ (i + 1)) ^ (-semigroupCharge a b (i + 1))).hasProd

/-- Nonvanishing of `semigroupChargeProduct a b q` on the open unit disk `‖q‖ < 1`. -/
theorem semigroupChargeProduct_ne_zero (a b : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    semigroupChargeProduct a b q ≠ 0 := by
  have hne : ∏' i : ℕ, (1 + ((1 - q ^ (i + 1)) ^ (-semigroupCharge a b (i + 1)) - 1)) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (fun i ↦ ?_)
      (summable_norm_chargeFactor_sub_one a b hq)
    rw [add_sub_cancel]
    refine zpow_ne_zero _ fun h0 ↦ ?_
    have hnorm : ‖q ^ (i + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero i)
    simp [(sub_eq_zero.mp h0).symm] at hnorm
  simpa only [semigroupChargeProduct_def, add_sub_cancel] using hne

@[simp, grind =] theorem semigroupChargeProduct_zero_right (a b : ℕ) :
    semigroupChargeProduct a b 0 = 1 := by
  simp [semigroupChargeProduct_def]

@[simp, grind =] theorem semigroupChargeProduct_one_left {b : ℕ} (hb : 1 ≤ b) (q : ℂ) :
    semigroupChargeProduct 1 b q = 1 := by
  simp [semigroupChargeProduct_def, semigroupCharge_one_left hb]

/-! ### Commuting nilpotent matrix varieties and the HJO conjecture -/

/-- The variety (carrier set) $M_n^{a,b}(F)$ of commuting nilpotent $n \times n$ matrix pairs
$(X, Y)$ over a semiring `F` satisfying $X^a = Y^b$. -/
@[expose]
def CurveNilpotentPair (F : Type*) [Semiring F] (a b n : ℕ) : Type _ :=
  {P : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
    IsNilpotent P.1 ∧ IsNilpotent P.2 ∧ Commute P.1 P.2 ∧ P.1 ^ a = P.2 ^ b}

/-- `CurveNilpotentPair F a b n` is finite whenever `F` is finite (without `DecidableEq F`). -/
instance instFiniteCurveNilpotentPair (F : Type*) [Semiring F] [Finite F] (a b n : ℕ) :
    Finite (CurveNilpotentPair F a b n) :=
  Subtype.finite

/-- At rank $n = 0$, $M_0^{a,b}(F)$ has cardinality $1$ over every semiring `F`. -/
@[simp, grind =] theorem natCard_curveNilpotentPair_zero (F : Type*) [Semiring F] (a b : ℕ) :
    Nat.card (CurveNilpotentPair F a b 0) = 1 := by
  have hsub : Subsingleton (Matrix (Fin 0) (Fin 0) F) :=
    ⟨fun A B ↦ Matrix.ext fun i ↦ Fin.elim0 i⟩
  exact Nat.card_eq_one_iff_exists.mpr
    ⟨⟨(0, 0), ⟨1, Subsingleton.elim _ _⟩, ⟨1, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩

/-- At rank $n = 0$, $\mathrm{GL}_0(F)$ has cardinality $1$ over every semiring `F`. -/
theorem natCard_generalLinearGroup_zero (F : Type*) [Semiring F] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 0) F) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨1, fun _ ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩

/-- Bijection $M_n^{a,b}(F) \simeq M_n^{a,b}(F')$ induced by a ring isomorphism `F ≃+* F'`. -/
def curveNilpotentPairEquivOfRingEquiv {F F' : Type*} [Semiring F] [Semiring F']
    (e : F ≃+* F') (a b n : ℕ) :
    CurveNilpotentPair F a b n ≃ CurveNilpotentPair F' a b n where
  toFun P :=
    ⟨(e.mapMatrix P.val.1, e.mapMatrix P.val.2), by
      rcases P.property with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hcomm, heq⟩
      exact ⟨⟨k₁, by rw [← map_pow, hk₁, map_zero]⟩, ⟨k₂, by rw [← map_pow, hk₂, map_zero]⟩,
        hcomm.map e.mapMatrix, by rw [← map_pow, ← map_pow, heq]⟩⟩
  invFun P :=
    ⟨(e.symm.mapMatrix P.val.1, e.symm.mapMatrix P.val.2), by
      rcases P.property with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hcomm, heq⟩
      exact ⟨⟨k₁, by rw [← map_pow, hk₁, map_zero]⟩, ⟨k₂, by rw [← map_pow, hk₂, map_zero]⟩,
        hcomm.map e.symm.mapMatrix, by rw [← map_pow, ← map_pow, heq]⟩⟩
  left_inv P :=
    Subtype.ext (Prod.ext (Matrix.ext fun i j ↦ by simp) (Matrix.ext fun i j ↦ by simp))
  right_inv P :=
    Subtype.ext (Prod.ext (Matrix.ext fun i j ↦ by simp) (Matrix.ext fun i j ↦ by simp))

/-- Multiplicative isomorphism $\mathrm{GL}_n(F) \simeq^* \mathrm{GL}_n(F')$ induced by a ring
isomorphism `F ≃+* F'`. -/
def generalLinearGroupEquivOfRingEquiv {F F' : Type*} [Semiring F] [Semiring F']
    (e : F ≃+* F') (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) F ≃* Matrix.GeneralLinearGroup (Fin n) F' :=
  Units.mapEquiv e.mapMatrix.toMulEquiv

/-- Orbital point-count series $\sum_{n = 0}^\infty |M_n^{a,b}(F)| / |\mathrm{GL}_n(F)|$. -/
noncomputable def curveOrbitalSeries (F : Type*) [Semiring F] (a b : ℕ) : ℂ :=
  ∑' n : ℕ, (Nat.card (CurveNilpotentPair F a b n) : ℂ) /
    (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℂ)

theorem curveOrbitalSeries_def (F : Type*) [Semiring F] (a b : ℕ) :
    curveOrbitalSeries F a b = ∑' n : ℕ, (Nat.card (CurveNilpotentPair F a b n) : ℂ) /
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℂ) := by rfl

/-- Ring-isomorphic semirings have equal orbital point-count series. -/
theorem curveOrbitalSeries_congr_ringEquiv {F F' : Type*} [Semiring F] [Semiring F']
    (e : F ≃+* F') (a b : ℕ) : curveOrbitalSeries F a b = curveOrbitalSeries F' a b := by
  rw [curveOrbitalSeries_def, curveOrbitalSeries_def]
  exact tsum_congr fun n ↦ by
    rw [Nat.card_congr (curveNilpotentPairEquivOfRingEquiv e a b n),
      Nat.card_congr (generalLinearGroupEquivOfRingEquiv e n).toEquiv]

/-- Normalized orbital curve point count
$P_{a,b}^{\mathrm{pt}}(F) = (|F|^{-1}; |F|^{-1})_\infty \, \mathcal{O}_{a,b}(F)$. -/
noncomputable def normalizedCurvePointCount (F : Type*) [Semiring F] (a b : ℕ) : ℂ :=
  TauCeti.qPochhammerInf ((Nat.card F : ℂ)⁻¹) ((Nat.card F : ℂ)⁻¹) * curveOrbitalSeries F a b

theorem normalizedCurvePointCount_def (F : Type*) [Semiring F] (a b : ℕ) :
    normalizedCurvePointCount F a b =
      TauCeti.qPochhammerInf ((Nat.card F : ℂ)⁻¹) ((Nat.card F : ℂ)⁻¹) *
        curveOrbitalSeries F a b := by rfl

/-- Ring-isomorphic semirings have equal normalized curve point counts. -/
theorem normalizedCurvePointCount_congr_ringEquiv {F F' : Type*} [Semiring F] [Semiring F']
    (e : F ≃+* F') (a b : ℕ) :
    normalizedCurvePointCount F a b = normalizedCurvePointCount F' a b := by
  rw [normalizedCurvePointCount_def, normalizedCurvePointCount_def,
    Nat.card_congr e.toEquiv, curveOrbitalSeries_congr_ringEquiv e a b]

/-- The Huang–Jiang–Oblomkov orbital point-count identity over a specific finite field `F`
(Huang, Jiang, and Oblomkov, *The Quot scheme of points on torus knot singularities*, unpublished
manuscript in preparation). -/
def HuangJiangOblomkovPointCountHypothesisFor (F : Type*) [Field F] [Fintype F] (a b : ℕ) :
    Prop :=
  Summable (fun n : ℕ ↦ (Nat.card (CurveNilpotentPair F a b n) : ℝ) /
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ)) ∧
    curveOrbitalSeries F a b = semigroupThetaSeries a b ((Fintype.card F : ℂ)⁻¹) *
      (TauCeti.qPochhammerInf ((Fintype.card F : ℂ)⁻¹) ((Fintype.card F : ℂ)⁻¹))⁻¹

@[simp, grind =] theorem huangJiangOblomkovPointCountHypothesisFor_iff (F : Type*) [Field F]
    [Fintype F] (a b : ℕ) :
    HuangJiangOblomkovPointCountHypothesisFor F a b ↔
      Summable (fun n : ℕ ↦ (Nat.card (CurveNilpotentPair F a b n) : ℝ) /
          (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ)) ∧
        curveOrbitalSeries F a b = semigroupThetaSeries a b ((Fintype.card F : ℂ)⁻¹) *
          (TauCeti.qPochhammerInf ((Fintype.card F : ℂ)⁻¹) ((Fintype.card F : ℂ)⁻¹))⁻¹ := by rfl

/-- The Huang–Jiang–Oblomkov orbital point-count hypothesis at `(a, b)` across all finite fields
(Huang, Jiang, and Oblomkov, *The Quot scheme of points on torus knot singularities*, unpublished
manuscript in preparation). -/
def HuangJiangOblomkovPointCountHypothesis (a b : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], HuangJiangOblomkovPointCountHypothesisFor F a b

@[simp, grind =] theorem huangJiangOblomkovPointCountHypothesis_iff {a b : ℕ} :
    HuangJiangOblomkovPointCountHypothesis a b ↔
      ∀ (F : Type) [Field F] [Fintype F], HuangJiangOblomkovPointCountHypothesisFor F a b := by rfl

private structure SmallFieldCarrier (k : ℕ) : Type where
  val : Fin k

private def smallFieldCarrierEquivFin (k : ℕ) : SmallFieldCarrier k ≃ Fin k :=
  ⟨fun x ↦ x.val, fun i ↦ ⟨i⟩, fun x ↦ by cases x; rfl, fun _ ↦ rfl⟩

/-- Universe-polymorphic finite-field transfer: `HuangJiangOblomkovPointCountHypothesis a b`
transfers from `Type 0` to any finite field `(F : Type u)` in an arbitrary universe `u`. -/
theorem HuangJiangOblomkovPointCountHypothesis.forField {a b : ℕ}
    (h : HuangJiangOblomkovPointCountHypothesis a b) (F : Type*) [Field F] [Fintype F] :
    HuangJiangOblomkovPointCountHypothesisFor F a b := by
  let k := Fintype.card F
  let e : SmallFieldCarrier k ≃ F := (smallFieldCarrierEquivFin k).trans (Fintype.equivFin F).symm
  let instFintype : Fintype (SmallFieldCarrier k) := Fintype.ofEquiv F e.symm
  let instField : Field (SmallFieldCarrier k) := e.field
  let re : SmallFieldCarrier k ≃+* F := e.ringEquiv
  have hcard : @Fintype.card (SmallFieldCarrier k) instFintype = Fintype.card F :=
    Fintype.card_congr e
  have hF₀ := @h (SmallFieldCarrier k) instField instFintype
  rw [huangJiangOblomkovPointCountHypothesisFor_iff] at hF₀ ⊢
  refine ⟨hF₀.1.congr fun n ↦ ?_, ?_⟩
  · rw [Nat.card_congr (curveNilpotentPairEquivOfRingEquiv re a b n),
      Nat.card_congr (generalLinearGroupEquivOfRingEquiv re n).toEquiv]
  · rw [← curveOrbitalSeries_congr_ringEquiv re a b, hF₀.2, hcard]

/-- Under `HuangJiangOblomkovPointCountHypothesisFor F a b`, the normalized curve point count
equals $Z_{a,b}(|F|^{-1})$. -/
theorem HuangJiangOblomkovPointCountHypothesisFor.normalizedCurvePointCount_eq
    {F : Type*} [Field F] [Fintype F] {a b : ℕ}
    (h : HuangJiangOblomkovPointCountHypothesisFor F a b) :
    normalizedCurvePointCount F a b = semigroupThetaSeries a b ((Fintype.card F : ℂ)⁻¹) := by
  have hnorm : ‖((Fintype.card F : ℂ)⁻¹)‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast, inv_lt_one_iff₀]
    exact Or.inr (by exact_mod_cast Fintype.one_lt_card)
  have hp_ne : TauCeti.qPochhammerInf ((Fintype.card F : ℂ)⁻¹) ((Fintype.card F : ℂ)⁻¹) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm hnorm
  rw [normalizedCurvePointCount_def, Nat.card_eq_fintype_card, h.2, mul_comm, mul_assoc,
    inv_mul_cancel₀ hp_ne, mul_one]

/-- Universe-polymorphic normalized point-count specialization under
`HuangJiangOblomkovPointCountHypothesis a b`. -/
theorem HuangJiangOblomkovPointCountHypothesis.normalizedCurvePointCount_eq {a b : ℕ}
    (h : HuangJiangOblomkovPointCountHypothesis a b) (F : Type*) [Field F] [Fintype F] :
    normalizedCurvePointCount F a b = semigroupThetaSeries a b ((Fintype.card F : ℂ)⁻¹) :=
  (h.forField F).normalizedCurvePointCount_eq

/-- The Huang–Jiang–Oblomkov $q$-series identity $Z_{a,b}(q) = P_{a,b}(q)$ on $\lVert q \rVert < 1$
for a fixed pair $(a, b)$. -/
def HuangJiangOblomkovConjectureAt (a b : ℕ) : Prop :=
  ∀ ⦃q : ℂ⦄, ‖q‖ < 1 → semigroupThetaSeries a b q = semigroupChargeProduct a b q

@[simp, grind =] theorem huangJiangOblomkovConjectureAt_iff {a b : ℕ} :
    HuangJiangOblomkovConjectureAt a b ↔
      ∀ ⦃q : ℂ⦄, ‖q‖ < 1 → semigroupThetaSeries a b q = semigroupChargeProduct a b q := by rfl

/-- The global Huang–Jiang–Oblomkov $q$-series conjecture: for all coprime integers $a, b > 1$ and
all $\lVert q \rVert < 1$, $Z_{a,b}(q) = P_{a,b}(q)$ (Huang, Jiang, and Oblomkov, *The Quot scheme
of points on torus knot singularities*, unpublished manuscript in preparation). -/
def HuangJiangOblomkovConjecture : Prop :=
  ∀ ⦃a b : ℕ⦄, 1 < a → 1 < b → a.Coprime b → HuangJiangOblomkovConjectureAt a b

@[simp, grind =] theorem huangJiangOblomkovConjecture_iff :
    HuangJiangOblomkovConjecture ↔
      ∀ ⦃a b : ℕ⦄, 1 < a → 1 < b → a.Coprime b → HuangJiangOblomkovConjectureAt a b := by rfl

/-- Unconditional degenerate identity: for $1 \le b$ and every $q \in \mathbb{C}$,
$Z_{1,b}(q) = P_{1,b}(q)$. -/
theorem semigroupThetaSeries_one_left_eq_semigroupChargeProduct {b : ℕ} (hb : 1 ≤ b) (q : ℂ) :
    semigroupThetaSeries 1 b q = semigroupChargeProduct 1 b q := by
  rw [semigroupThetaSeries_one_left, semigroupChargeProduct_one_left hb]

/-- Unconditional verification of `HuangJiangOblomkovConjectureAt 1 b` for all `1 ≤ b`. -/
theorem huangJiangOblomkovConjectureAt_one_left {b : ℕ} (hb : 1 ≤ b) :
    HuangJiangOblomkovConjectureAt 1 b :=
  fun q _ ↦ semigroupThetaSeries_one_left_eq_semigroupChargeProduct hb q

end AddSubmonoid
