module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.DuffinSchaeffer

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Dichotomy
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# The Koukoulopoulos–Maynard Theorem on the Duffin–Schaeffer Conjecture

This module establishes measurability, exact level-$q$ Lebesgue measure formulas, periodicity
full-measure equivalences, Dirichlet's coprime full-measure base case, and radius-form sharpness
counterexamples under standard Lean axioms, proves the **Koukoulopoulos–Maynard theorem**
(resolving the Duffin–Schaeffer conjecture) unconditionally via the GCD-graph compression proof
in `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Dichotomy`, and derives its
almost-everywhere, unit-interval, rational-radius, necessary-and-sufficient convergence/divergence,
and zero–one measure dichotomy consequences.

## Main results

The declarations below lie in `namespace PaperLib.DiophantineApproximation` (two long names omit
the `PaperLib.DiophantineApproximation.` prefix to stay within 100 columns):

- `PaperLib.DiophantineApproximation.measurableSet_coprimeResonantSet`,
  `PaperLib.DiophantineApproximation.measurableSet_coprimeApproximableSet`: Borel measurability of
  the coprime resonant sets $\mathcal{A}^{\mathrm{cop}}(\psi, q)$ (`TauCeti.coprimeResonantSet`)
  and the $\limsup$ approximable set $\mathcal{W}^{\mathrm{cop}}(\psi)$
  (`TauCeti.coprimeApproximableSet`).
- `PaperLib.DiophantineApproximation.volume_coprimeResonantSet_inter_Ico_le_of_one_le`,
  `PaperLib.DiophantineApproximation.volume_coprimeResonantSet_inter_Ico_eq`: general level-$q$
  measure upper bound on $[0, 1)$ for $q \ge 1$ and exact measure equality
  $\mathrm{vol}(\mathcal{A}^{\mathrm{cop}}(\psi, q) \cap [0, 1)) = 2\,\varphi(q)\,\psi(q)/q$ when
  $0 \le \psi(q) \le 1/2$.
- `PaperLib.DiophantineApproximation.ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one`,
  `PaperLib.DiophantineApproximation.volume_coprimeApproximableSet_inter_Icc_eq_one_iff`:
  equivalence between Lebesgue almost-everywhere membership on $\mathbb{R}$, measure $1$ on
  $[0, 1]$, and measure $1$ on $[0, 1)$.
- `PaperLib.DiophantineApproximation.volume_coprimeApproximableSet_const_one_inter_Ico_eq_one`,
  `PaperLib.DiophantineApproximation.Irrational.mem_coprimeApproximableSet_inv`,
  `PaperLib.DiophantineApproximation.ae_mem_coprimeApproximableSet_inv`,
  `PaperLib.DiophantineApproximation.volume_coprimeApproximableSet_inv_inter_Ico_eq_one`:
  unconditional full-measure base cases on $[0, 1)$ for $\psi \equiv 1$ and Dirichlet's rate
  $\psi(q) = q^{-1}$, proved under standard Lean axioms.
- `exists_nonneg_not_summable_mul_volume_coprimeApproximableSet_mul_eq_zero`:
  radius-form sharpness counterexample proved under standard Lean axioms, exhibiting
  $\varepsilon : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with $\sum_q q\,\varepsilon(q) = \infty$ yet
  $\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(q \mapsto q\,\varepsilon(q))) = 0$.
- `PaperLib.DiophantineApproximation.koukoulopoulos_maynard_duffin_schaeffer`: unconditional
  theorem giving $\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(\psi) \cap [0, 1)) = 1$ whenever
  $\psi(q) \ge 0$ for $q \ge 1$ and $\sum_q \varphi(q)\,\psi(q)/q = \infty$.
- `PaperLib.DiophantineApproximation.ae_mem_coprimeApproximableSet_of_not_summable`,
  `volume_coprimeApproximableSet_inter_Icc_eq_one_of_not_summable`,
  `PaperLib.DiophantineApproximation.koukoulopoulos_maynard_duffin_schaeffer_mul`,
  `PaperLib.DiophantineApproximation.ae_mem_coprimeApproximableSet_mul_of_not_summable`,
  `PaperLib.DiophantineApproximation.duffin_schaeffer_volume_inter_Ico_eq_one_iff`,
  `PaperLib.DiophantineApproximation.duffin_schaeffer_ae_mem_iff`,
  `PaperLib.DiophantineApproximation.duffin_schaeffer_volume_inter_Ico_eq_zero_iff`,
  `PaperLib.DiophantineApproximation.volume_coprimeApproximableSet_inter_Ico_eq_zero_or_one`:
  consequences giving full-measure, rational-radius, necessary-and-sufficient
  convergence/divergence characterizations, and the zero–one measure dichotomy.

## Implementation notes

This module has a 1-to-1 companion outline and
literature annotations in
`annotations/PaperLib/NumberTheory/DiophantineApproximation/Metric/KoukoulopoulosMaynard.jsonl`.
The underlying set definitions `TauCeti.coprimeResonantSet` and `TauCeti.coprimeApproximableSet`
(along with their basic API and the convergent Duffin–Schaeffer theorem) are imported from
`PaperLib.NumberTheory.DiophantineApproximation.Metric.DuffinSchaeffer`, while the divergent
full-measure proof is imported from
`PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Dichotomy`.

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin-Schaeffer conjecture*, *Ann. of Math. (2)*
  **192** (2020), no. 1, 251–307, `doi:10.4007/annals.2020.192.1.5`.
- R. J. Duffin and A. C. Schaeffer, *Khintchine's problem in metric Diophantine approximation*,
  *Duke Math. J.* **8** (1941), no. 2, 243–255, `doi:10.1215/s0012-7094-41-00818-9`.
- P. X. Gallagher, *Approximation by reduced fractions*, *J. Math. Soc. Japan* **13** (1961),
  no. 4, 342–345, `doi:10.2969/jmsj/01340342`.
- A. Haynes, A. Pollington, and S. Velani, *The Duffin-Schaeffer Conjecture with extra
  divergence*, *Math. Ann.* **353** (2012), no. 1, 259–273, `doi:10.1007/s00208-011-0683-y`.
- C. Aistleitner, T. Lachmann, M. Munsch, N. Technau, and A. Zafeiropoulos, *The Duffin-Schaeffer
  conjecture with extra divergence*, *Adv. Math.* **356** (2019), 106808,
  `doi:10.1016/j.aim.2019.106808`.
- G. Harman, *Metric Number Theory*, London Mathematical Society Monographs,
  Oxford University Press, 1998, `doi:10.1093/oso/9780198500834.001.0001`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* Kannan Soundararajan, *The work of James Maynard*, arXiv:2207.03463 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PaperLib.DiophantineApproximation

/-! ### Measurability, Exact Level-`q` Measure, Base Cases, and Sharpness -/

section StandardAxioms

/-- Every level-`q` coprime resonant set `TauCeti.coprimeResonantSet ψ q` is Borel measurable. -/
theorem measurableSet_coprimeResonantSet (ψ : ℕ → ℝ) (q : ℕ) :
    MeasurableSet (coprimeResonantSet ψ q) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
  · have h_eq : coprimeResonantSet ψ q =
        ⋃ (a : ℤ) (_ : IsCoprime a (q : ℤ)), {x : ℝ | |(q : ℝ) * x - a| ≤ ψ q} := by
      ext x
      simp [mem_coprimeResonantSet, hq]
    rw [h_eq]
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact (isClosed_le (((continuous_const.mul continuous_id).sub continuous_const).abs)
      continuous_const).measurableSet

/-- The coprime $\psi$-approximable $\limsup$ set `TauCeti.coprimeApproximableSet ψ` is Borel
measurable. -/
theorem measurableSet_coprimeApproximableSet (ψ : ℕ → ℝ) :
    MeasurableSet (coprimeApproximableSet ψ) := by
  have h_eq : coprimeApproximableSet ψ =
      ⋂ N : ℕ, ⋃ q : ℕ, ⋃ (_ : N ≤ q), coprimeResonantSet ψ q := by
    ext x
    simp only [coprimeApproximableSet_def, mem_limsup_iff_frequently_mem, frequently_atTop,
      mem_iInter, mem_iUnion, exists_prop]
  rw [h_eq]
  exact MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_coprimeResonantSet ψ q

/-- General upper bound on the Lebesgue measure of `coprimeResonantSet ψ q ∩ [0, 1)` for every
positive denominator $q \ge 1$. -/
theorem volume_coprimeResonantSet_inter_Ico_le_of_one_le {ψ : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) :
    volume (coprimeResonantSet ψ q ∩ Set.Ico 0 1) ≤
      ENNReal.ofReal (2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ))) := by
  classical
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  let R : Finset ℕ := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  have hR_card : R.card = Nat.totient q := by
    simp only [R, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hsub : coprimeResonantSet ψ q ∩ Set.Ico 0 1 ⊆
      ⋃ r ∈ R, ⋃ k : ℤ,
        (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩
            Set.Ico (-(k : ℝ)) (1 - (k : ℝ))) := by
    rintro x ⟨hx_res, hx_ico⟩
    obtain ⟨_, a, ha_cop, ha_le⟩ := mem_coprimeResonantSet.mp hx_res
    let k : ℤ := a / (q : ℤ)
    let rZ : ℤ := a % (q : ℤ)
    have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg a hqZ
    have hrZ_lt : rZ < q := Int.emod_lt_of_pos a (by exact_mod_cast hq)
    let r : ℕ := rZ.toNat
    have hr_cast : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nn
    have ha_eq : a = (q : ℤ) * k + (r : ℤ) := by
      rw [hr_cast]; exact (Int.mul_ediv_add_emod a q).symm
    have hr_cop : Nat.Coprime r q := by
      rw [← Nat.isCoprime_iff_coprime]
      have hcop' : IsCoprime ((r : ℤ) + (q : ℤ) * k) (q : ℤ) := by
        rw [add_comm, ← ha_eq]; exact ha_cop
      exact IsCoprime.add_mul_left_left_iff.mp hcop'
    refine mem_iUnion₂.mpr ⟨r,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_cop⟩,
      mem_iUnion.mpr ⟨k, ?_, by linarith [hx_ico.1], by linarith [hx_ico.2]⟩⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hdiff :
        (x - (k : ℝ)) - (r : ℝ) / (q : ℝ) = ((q : ℝ) * x - (a : ℝ)) / (q : ℝ) := by
      have haR : (a : ℝ) = (q : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast ha_eq
      rw [haR]; field_simp [hqR.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hqR]
    exact div_le_div_of_nonneg_right ha_le hqR.le
  let I : ℤ → Set ℝ := fun k ↦ Set.Ico (-(k : ℝ)) (1 - (k : ℝ))
  have hpiece : ∀ r ∈ R, volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
      (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) ≤
      ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := fun r _ ↦ by
    let B := Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ))
    have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint (B ∩ I k₁) (B ∩ I k₂)) := by
      intro k₁ k₂ hne; rw [Set.disjoint_iff]; rintro y ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
      rw [Set.mem_Ico] at hy1 hy2
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
        linarith [hy1.2, hy2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
        linarith [hy1.1, hy2.2]
    have hmeas : ∀ k : ℤ, MeasurableSet (B ∩ I k) := fun _ ↦
      measurableSet_closedBall.inter measurableSet_Ico
    calc volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B ∩ I k))
        ≤ ∑' k : ℤ, volume ((fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B ∩ I k)) :=
          measure_iUnion_le _
      _ = ∑' k : ℤ, volume (B ∩ I k) := by
          congr 1; funext k
          simpa [sub_eq_add_neg] using measure_preimage_add_right volume (-(k : ℝ)) (B ∩ I k)
      _ = volume (⋃ k : ℤ, (B ∩ I k)) := (measure_iUnion hdisj hmeas).symm
      _ ≤ volume B := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
      _ = ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := by rw [Real.volume_closedBall]
  calc volume (coprimeResonantSet ψ q ∩ Set.Ico 0 1)
      ≤ volume (⋃ r ∈ R, ⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) :=
        measure_mono hsub
    _ ≤ ∑ r ∈ R, volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ R, ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := Finset.sum_le_sum hpiece
    _ = (Nat.totient q : ℝ≥0∞) * ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := by
        rw [Finset.sum_const, hR_card, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring

/-- Exact Lebesgue measure of the level-`q` coprime resonant set on $[0, 1)$ when $q \ge 1$ and
$0 \le \psi(q) \le 1/2$:
$\mathrm{vol}(\mathcal{A}^{\mathrm{cop}}(\psi, q) \cap [0, 1)) = 2\,\varphi(q)\,\psi(q)/q$. -/
theorem volume_coprimeResonantSet_inter_Ico_eq {ψ : ℕ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hψ0 : 0 ≤ ψ q) (hψ : ψ q ≤ 1 / 2) :
    volume (coprimeResonantSet ψ q ∩ Set.Ico 0 1) =
      ENNReal.ofReal (2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ))) := by
  refine le_antisymm (volume_coprimeResonantSet_inter_Ico_le_of_one_le hq) ?_
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hsub : Set.Ioo 0 (ψ 1) ∪ Set.Ioo (1 - ψ 1) 1 ⊆
        coprimeResonantSet ψ 1 ∩ Set.Ico 0 1 := by
      rintro x (hx | hx)
      · refine ⟨⟨Nat.one_pos, 0, isCoprime_one_right, ?_⟩, hx.1.le, by linarith [hx.2]⟩
        simp only [Nat.cast_one, one_mul, Int.cast_zero, sub_zero, abs_of_pos hx.1]
        exact hx.2.le
      · refine ⟨⟨Nat.one_pos, 1, isCoprime_one_right, ?_⟩, by linarith [hx.1], hx.2⟩
        simp only [Nat.cast_one, one_mul, Int.cast_one]
        rw [abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdisj : Disjoint (Set.Ioo 0 (ψ 1)) (Set.Ioo (1 - ψ 1) 1) := by
      rw [Set.disjoint_iff]
      rintro x ⟨hx1, hx2⟩
      linarith [hx1.2, hx2.1]
    calc ENNReal.ofReal (2 * ((Nat.totient 1 : ℝ) * ψ 1 / ((1 : ℕ) : ℝ)))
        = ENNReal.ofReal (ψ 1) + ENNReal.ofReal (ψ 1) := by
          rw [Nat.totient_one, Nat.cast_one, one_mul, div_one, two_mul,
            ENNReal.ofReal_add hψ0 hψ0]
      _ = volume (Set.Ioo 0 (ψ 1) ∪ Set.Ioo (1 - ψ 1) 1) := by
          rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
            sub_zero, sub_sub_cancel]
      _ ≤ volume (coprimeResonantSet ψ 1 ∩ Set.Ico 0 1) := measure_mono hsub
  · classical
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    let R : Finset ℕ := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
    have hR_card : R.card = Nat.totient q := by
      simp only [R, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    let J : ℕ → Set ℝ := fun r ↦
      Set.Ioo (((r : ℝ) - ψ q) / (q : ℝ)) (((r : ℝ) + ψ q) / (q : ℝ))
    have hr_bounds : ∀ {r : ℕ}, r ∈ R → 1 ≤ r ∧ r ≤ q - 1 := fun {r} hr ↦ by
      obtain ⟨hr_lt, hr_cop⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at hr_lt
      have hr_ne : r ≠ 0 := by
        rintro rfl
        have h1 : q = 1 := Nat.coprime_zero_left q |>.mp hr_cop
        omega
      omega
    have hsub : (⋃ r ∈ R, J r) ⊆ coprimeResonantSet ψ q ∩ Set.Ico 0 1 := by
      intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx
      obtain ⟨hr1, hr_hi⟩ := hr_bounds hr
      have hr1R : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
      have hr_hiR : (r : ℝ) ≤ (q : ℝ) - 1 := by
        have : (r : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : r + 1 ≤ q)
        linarith
      have hlo : 0 < ((r : ℝ) - ψ q) / (q : ℝ) := div_pos (by linarith) hqR
      have hhi : ((r : ℝ) + ψ q) / (q : ℝ) < 1 := (div_lt_one hqR).mpr (by linarith)
      refine ⟨⟨hq, (r : ℤ), Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp hr).2, ?_⟩,
        (hlo.trans hxr.1).le, hxr.2.trans hhi⟩
      have hlt1 : (r : ℝ) - ψ q < (q : ℝ) * x := by
        have := (div_lt_iff₀ hqR).mp hxr.1
        linarith
      have hlt2 : (q : ℝ) * x < (r : ℝ) + ψ q := by
        have := (lt_div_iff₀ hqR).mp hxr.2
        linarith
      rw [Int.cast_natCast, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hdisj : (R : Set ℕ).PairwiseDisjoint J := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      rintro x ⟨hx1, hx2⟩
      rcases lt_or_gt_of_ne hne with h | h
      · have hr12 : (r₁ : ℝ) + 1 ≤ r₂ := by exact_mod_cast h
        have hmid : ((r₁ : ℝ) + ψ q) / (q : ℝ) ≤ ((r₂ : ℝ) - ψ q) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hqR.le
        linarith [hx1.2, hx2.1]
      · have hr21 : (r₂ : ℝ) + 1 ≤ r₁ := by exact_mod_cast h
        have hmid : ((r₂ : ℝ) + ψ q) / (q : ℝ) ≤ ((r₁ : ℝ) - ψ q) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hqR.le
        linarith [hx2.2, hx1.1]
    calc ENNReal.ofReal (2 * ((Nat.totient q : ℝ) * ψ q / (q : ℝ)))
        = (Nat.totient q : ℝ≥0∞) * ENNReal.ofReal (2 * ψ q / (q : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
      _ = ∑ r ∈ R, volume (J r) := by
          have hvolJ : ∀ r : ℕ, volume (J r) = ENNReal.ofReal (2 * ψ q / (q : ℝ)) := fun r ↦ by
            rw [Real.volume_Ioo]
            congr 1; ring
          simp [hvolJ, Finset.sum_const, hR_card, nsmul_eq_mul]
      _ = volume (⋃ r ∈ R, J r) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo).symm
      _ ≤ volume (coprimeResonantSet ψ q ∩ Set.Ico 0 1) := measure_mono hsub

private lemma univ_eq_iUnion_Ico_translates :
    (Set.univ : Set ℝ) = ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' Set.Ico 0 1 := by
  ext x
  simp only [mem_univ, mem_iUnion, mem_preimage, mem_Ico, true_iff]
  refine ⟨-⌊x⌋, ?_, ?_⟩
  · simp only [Int.cast_neg]; linarith [Int.floor_le x]
  · simp only [Int.cast_neg]; linarith [Int.lt_floor_add_one x]

/-- Equivalence between Lebesgue almost-everywhere membership in `coprimeApproximableSet ψ` on
$\mathbb{R}$ and full Lebesgue measure $1$ on the half-open unit interval $[0, 1)$. -/
theorem ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one {ψ : ℕ → ℝ} :
    (∀ᵐ x : ℝ ∂volume, x ∈ coprimeApproximableSet ψ) ↔
      volume (coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 1 := by
  constructor
  · intro hae
    have hae_eq : (coprimeApproximableSet ψ ∩ Set.Ico 0 1 : Set ℝ) =ᵐ[volume] Set.Ico 0 1 :=
      Filter.eventuallyEqSet_iff.mpr (hae.mono fun x hx ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩)
    rw [measure_congr hae_eq, Real.volume_Ico]
    norm_num
  · intro hvol
    rw [ae_iff]
    have hmeas : MeasurableSet (coprimeApproximableSet ψ ∩ Set.Ico 0 1) :=
      (measurableSet_coprimeApproximableSet ψ).inter measurableSet_Ico
    have hfin : volume (coprimeApproximableSet ψ ∩ Set.Ico 0 1) ≠ ⊤ := by
      rw [hvol]; exact ENNReal.one_ne_top
    have hnull_Ico : volume (Set.Ico (0 : ℝ) 1 \ coprimeApproximableSet ψ) = 0 := by
      rw [show Set.Ico (0 : ℝ) 1 \ coprimeApproximableSet ψ =
          Set.Ico (0 : ℝ) 1 \ (coprimeApproximableSet ψ ∩ Set.Ico 0 1) by ext x; simp,
        measure_sdiff inter_subset_right hmeas.nullMeasurableSet hfin,
        hvol, Real.volume_Ico]
      norm_num
    have hcov : (coprimeApproximableSet ψ)ᶜ ⊆
        ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹'
          (Set.Ico (0 : ℝ) 1 \ coprimeApproximableSet ψ) := by
      intro x hx
      obtain ⟨z, hz⟩ := mem_iUnion.mp (univ_eq_iUnion_Ico_translates ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨z, hz, fun hm ↦
        hx ((add_intCast_mem_coprimeApproximableSet_iff z).mp hm)⟩
    refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun z ↦ ?_)
    rwa [measure_preimage_add_right]

/-- Equivalence between full Lebesgue measure $1$ of `coprimeApproximableSet ψ` on $[0, 1]$ and on
$[0, 1)$. -/
theorem volume_coprimeApproximableSet_inter_Icc_eq_one_iff {ψ : ℕ → ℝ} :
    volume (coprimeApproximableSet ψ ∩ Set.Icc 0 1) = 1 ↔
      volume (coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 1 := by
  rw [measure_congr (ae_eq_set_inter .rfl Ico_ae_eq_Icc.symm)]

/-- Unconditional constant base case on $[0, 1)$ under standard Lean axioms:
$\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(1) \cap [0, 1)) = 1$. -/
theorem volume_coprimeApproximableSet_const_one_inter_Ico_eq_one :
    volume (coprimeApproximableSet (fun _ ↦ 1) ∩ Set.Ico 0 1) = 1 := by
  rw [coprimeApproximableSet_const_one_eq_univ, Set.univ_inter, Real.volume_Ico]
  norm_num

/-- Every irrational real number belongs to `coprimeApproximableSet (fun q ↦ (q : ℝ)⁻¹)` by
Dirichlet's rational approximation theorem. -/
theorem Irrational.mem_coprimeApproximableSet_inv {x : ℝ} (hx : Irrational x) :
    x ∈ coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ)⁻¹) := by
  rw [mem_coprimeApproximableSet_iff_frequently, frequently_atTop]
  intro N
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
  have hfin := (Metric.isBounded_closedBall (x := x) (r := 1)).finite_setOf_rat_den_le N
  obtain ⟨r, hr_lt, hr_not_fin⟩ := (hinf.sdiff hfin).nonempty
  have hr_ball : (r : ℝ) ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
    have hden1 : (1 : ℝ) ≤ r.den := Nat.one_le_cast.mpr r.pos
    have h1 : (1 : ℝ) / (r.den : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    exact (hr_lt.trans_le h1).le
  have hrN : N ≤ r.den := by
    by_contra! hlt
    exact hr_not_fin ⟨hlt.le, hr_ball⟩
  refine ⟨r.den, hrN, r.pos, r.num, ?_, ?_⟩
  · rcases Int.natAbs_eq r.num with hnum | hnum <;> rw [hnum]
    · exact Nat.isCoprime_iff_coprime.mpr r.reduced
    · exact (Nat.isCoprime_iff_coprime.mpr r.reduced).neg_left
  · have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
    have hdiff : (r.den : ℝ) * x - (r.num : ℝ) = (r.den : ℝ) * (x - (r : ℝ)) := by
      rw [Rat.cast_def]; field_simp [hden_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos hden_pos]
    calc (r.den : ℝ) * |x - (r : ℝ)|
        ≤ (r.den : ℝ) * (1 / (r.den : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hr_lt.le hden_pos.le
      _ = (r.den : ℝ)⁻¹ := by field_simp [hden_pos.ne']

/-- Lebesgue almost every real number belongs to `coprimeApproximableSet (fun q ↦ (q : ℝ)⁻¹)`. -/
theorem ae_mem_coprimeApproximableSet_inv :
    ∀ᵐ x : ℝ ∂volume, x ∈ coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ)⁻¹) := by
  filter_upwards [(Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume] with x hx
  exact (Irrational.mem_coprimeApproximableSet_inv (by simpa [Irrational] using hx))

/-- **Dirichlet rate base case on $[0, 1)$** (proved under standard Lean axioms): at
$\psi(q) = q^{-1}$, the coprime approximable set $\mathcal{W}^{\mathrm{cop}}(q \mapsto q^{-1})$ has
Lebesgue measure $1$ on $[0, 1)$. -/
theorem volume_coprimeApproximableSet_inv_inter_Ico_eq_one :
    volume (coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ)⁻¹) ∩ Set.Ico 0 1) = 1 :=
  ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one.mp ae_mem_coprimeApproximableSet_inv

/-- **Radius-form sharpness counterexample** (proved under standard Lean axioms): there exists a
nonnegative sequence $\varepsilon : \mathbb{N} \to \mathbb{R}_{\ge 0}$ such that
$\sum_{q=0}^\infty q\,\varepsilon(q) = \infty$ while the coprime approximable set
$\mathcal{W}^{\mathrm{cop}}(q \mapsto q\,\varepsilon(q))$ has Lebesgue measure zero, demonstrating
that replacing $\varphi(q)$ by $q$ in the radius-form series $\sum_q \varphi(q)\,\varepsilon(q)$
fails. -/
theorem exists_nonneg_not_summable_mul_volume_coprimeApproximableSet_mul_eq_zero :
    ∃ ε : ℕ → ℝ,
      (∀ q, 0 ≤ ε q) ∧
      ¬ Summable (fun q : ℕ ↦ (q : ℝ) * ε q) ∧
      volume (coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ) * ε q)) = 0 := by
  obtain ⟨ψ, hψ_nn, hψ_nsum, hvol⟩ :=
    exists_nonneg_not_summable_volume_coprimeApproximableSet_eq_zero
  let ε : ℕ → ℝ := fun q ↦ if q = 0 then 0 else ψ q / (q : ℝ)
  have hmul_eq : ∀ q : ℕ, 1 ≤ q → (q : ℝ) * ε q = ψ q := fun q hq ↦ by
    have hq0 : q ≠ 0 := Nat.pos_iff_ne_zero.mp hq
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    simp [ε, hq0, mul_div_cancel₀ _ hqR]
  refine ⟨ε, fun q ↦ ?_, fun hsum ↦ hψ_nsum ?_, ?_⟩
  · dsimp only [ε]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hψ_nn q) (Nat.cast_nonneg q)
  · rw [← summable_nat_add_iff 1]
    have hsum1 := (summable_nat_add_iff 1).mpr hsum
    refine hsum1.congr fun k ↦ ?_
    exact hmul_eq (k + 1) (Nat.succ_pos k)
  · have hset_eq : coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ) * ε q) =
        coprimeApproximableSet ψ :=
      Set.Subset.antisymm
        (coprimeApproximableSet_mono fun q hq ↦ (hmul_eq q hq).le)
        (coprimeApproximableSet_mono fun q hq ↦ (hmul_eq q hq).ge)
    rwa [hset_eq]

end StandardAxioms

/-! ### Koukoulopoulos–Maynard Theorem and Zero–One Dichotomy Consequences -/

section MainTheorem

/-- **Koukoulopoulos–Maynard Theorem (Duffin–Schaeffer Conjecture)**
(D. Koukoulopoulos and J. Maynard, *On the Duffin-Schaeffer conjecture*, *Ann. of Math. (2)*
**192** (2020), no. 1, 251–307, Theorem 1, `doi:10.4007/annals.2020.192.1.5`): if `ψ : ℕ → ℝ`
satisfies `0 ≤ ψ q` for all `q ≥ 1` and the totient-weighted series `∑ q, φ(q) ψ(q) / q`
diverges, then `coprimeApproximableSet ψ ∩ [0, 1)` has Lebesgue measure `1`. -/
theorem koukoulopoulos_maynard_duffin_schaeffer {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ))) :
    volume (coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 1 :=
  open PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore in
  volume_coprimeApproximableSet_inter_Ico_eq_one_of_not_summable hψ hdiv

/-- Almost-everywhere formulation of the Koukoulopoulos–Maynard theorem across $\mathbb{R}$. -/
theorem ae_mem_coprimeApproximableSet_of_not_summable {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ))) :
    ∀ᵐ x : ℝ ∂volume, x ∈ coprimeApproximableSet ψ :=
  ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one.mpr
    (koukoulopoulos_maynard_duffin_schaeffer hψ hdiv)

/-- Closed unit-interval $[0, 1]$ formulation of the Koukoulopoulos–Maynard theorem. -/
theorem volume_coprimeApproximableSet_inter_Icc_eq_one_of_not_summable {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ))) :
    volume (coprimeApproximableSet ψ ∩ Set.Icc 0 1) = 1 :=
  volume_coprimeApproximableSet_inter_Icc_eq_one_iff.mpr
    (koukoulopoulos_maynard_duffin_schaeffer hψ hdiv)

/-- Rational-center radius formulation ($\psi(q) = q\,\varepsilon(q)$) of the
Koukoulopoulos–Maynard theorem on $[0, 1)$: if $\varepsilon(q) \ge 0$ for all $q \ge 1$ and
$\sum_q \varphi(q)\,\varepsilon(q) = \infty$, then
$\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(q \mapsto q\,\varepsilon(q)) \cap [0, 1)) = 1$. -/
theorem koukoulopoulos_maynard_duffin_schaeffer_mul {ε : ℕ → ℝ}
    (hε : ∀ q, 1 ≤ q → 0 ≤ ε q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ε q)) :
    volume (coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ) * ε q) ∩ Set.Ico 0 1) = 1 := by
  refine koukoulopoulos_maynard_duffin_schaeffer
    (fun q hq ↦ mul_nonneg (Nat.cast_nonneg q) (hε q hq)) (fun hsum ↦ hdiv ?_)
  refine hsum.congr fun q ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    field_simp [hqR]

/-- Almost-everywhere rational-center radius formulation ($\psi(q) = q\,\varepsilon(q)$) of the
Koukoulopoulos–Maynard theorem on $\mathbb{R}$. -/
theorem ae_mem_coprimeApproximableSet_mul_of_not_summable {ε : ℕ → ℝ}
    (hε : ∀ q, 1 ≤ q → 0 ≤ ε q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ε q)) :
    ∀ᵐ x : ℝ ∂volume, x ∈ coprimeApproximableSet (fun q : ℕ ↦ (q : ℝ) * ε q) :=
  ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one.mpr
    (koukoulopoulos_maynard_duffin_schaeffer_mul hε hdiv)

/-- **Full-measure criterion for Duffin–Schaeffer**: for $\psi(q) \ge 0$ ($q \ge 1$),
$\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(\psi) \cap [0, 1)) = 1$ if and only if
$\sum_q \varphi(q)\,\psi(q)/q$ diverges. -/
theorem duffin_schaeffer_volume_inter_Ico_eq_one_iff {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    volume (coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 1 ↔
      ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ)) :=
  ⟨fun h1 hsum ↦ one_ne_zero (h1.symm.trans (measure_mono_null inter_subset_left
      (volume_coprimeApproximableSet_eq_zero_of_summable hψ hsum))),
   koukoulopoulos_maynard_duffin_schaeffer hψ⟩

/-- Almost-everywhere membership criterion for Duffin–Schaeffer on $\mathbb{R}$. -/
theorem duffin_schaeffer_ae_mem_iff {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    (∀ᵐ x : ℝ ∂volume, x ∈ coprimeApproximableSet ψ) ↔
      ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ)) :=
  ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one.trans
    (duffin_schaeffer_volume_inter_Ico_eq_one_iff hψ)

/-- **Measure-zero criterion for Duffin–Schaeffer**: for $\psi(q) \ge 0$ ($q \ge 1$),
$\mathrm{vol}(\mathcal{W}^{\mathrm{cop}}(\psi) \cap [0, 1)) = 0$ if and only if
$\sum_q \varphi(q)\,\psi(q)/q$ converges. -/
theorem duffin_schaeffer_volume_inter_Ico_eq_zero_iff {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    volume (coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 0 ↔
      Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ)) :=
  ⟨fun h0 ↦ by_contra fun hdiv ↦
      one_ne_zero ((koukoulopoulos_maynard_duffin_schaeffer hψ hdiv).symm.trans h0),
   fun hsum ↦ measure_mono_null inter_subset_left
      (volume_coprimeApproximableSet_eq_zero_of_summable hψ hsum)⟩

/-- **Duffin–Schaeffer zero–one Lebesgue measure dichotomy** on $[0, 1)$ for nonnegative error
functions $\psi(q) \ge 0$ ($q \ge 1$). -/
theorem volume_coprimeApproximableSet_inter_Ico_eq_zero_or_one {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    volume (coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 0 ∨
      volume (coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 1 := by
  by_cases hsum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q / (q : ℝ))
  · exact Or.inl ((duffin_schaeffer_volume_inter_Ico_eq_zero_iff hψ).mpr hsum)
  · exact Or.inr ((duffin_schaeffer_volume_inter_Ico_eq_one_iff hψ).mpr hsum)

end MainTheorem

end PaperLib.DiophantineApproximation
