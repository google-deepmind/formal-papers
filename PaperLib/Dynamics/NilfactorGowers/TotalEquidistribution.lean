module

public import PaperLib.Dynamics.NilfactorGowers.MalcevQuotient
public import PaperLib.Dynamics.NilfactorGowers.NilmanifoldEquidistribution

import PaperLib.Dynamics.NilfactorGowers.MalcevInduction
import PaperLib.Dynamics.NilfactorGowers.MalcevTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Total Quantitative Nilmanifold Equidistribution

Unconditional proof under standard Lean axioms of the **total $\delta$-equidistribution** version
of the Green–Tao quantitative nilmanifold equidistribution theorem (Green and Tao,
*Ann. of Math.* **175**(2) (2012), 465–540; Shao and Teräväinen, *Discrete Anal.* (2021),
Paper No. 21): a polynomial orbit on a filtered Malcev nilmanifold $(G/\Gamma, F, \mathcal{X})$ of
bounded complexity is either $\delta$-equidistributed along every arithmetic progression of length
at least $\delta N$ contained in $\{1, \dots, N\}$, or admits a nontrivial horizontal character of
polynomially bounded Malcev modulus and $C^\infty[N]$-smoothness norm.

## Main declarations

* `QuotientGroup.IsCoordEquidistributed`, `QuotientGroup.IsCoordTotallyEquidistributed` (with
  `_def`, `_iff`, monotonicity, and projection lemmas).
* `QuotientGroup.coord_malcev_total_dichotomy`: uniform coordinate-level total equidistribution
  dichotomy deduced from `QuotientGroup.coord_malcev_dichotomy_uniform` via
  `QuotientGroup.IsCoordPolySeq.comp_affine`, `AddCircle.smoothnessNorm_progression_pullback`, and
  `QuotientGroup.small_N_coord_obstruction`.
* `QuotientGroup.IsTotallyQuantitativelyEquidistributed`, `QuotientGroup.HasTotalOrbitDichotomy`
  (with `_def`, `_iff`, monotonicity, and projection lemmas to single-scale equidistribution).
* `QuotientGroup.green_tao_total_equidistribution`: universe-polymorphic Lie-group total
  equidistribution dichotomy transferred across `MalcevBridge`.
* `QuotientGroup.weyl_torus_total_dichotomy`,
  `QuotientGroup.not_hasTotalOrbitDichotomy_neg_exponent`: multidimensional Euclidean torus
  instantiation and negative-exponent sharpness counterexample.

## References

* Khalid Younis, *Sets whose differences avoid a bracket quadratic*, arXiv:2608.30078 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Manifold Topology

namespace QuotientGroup

/-! ### Section 1: Coordinate Equidistribution and Total Equidistribution Predicates -/

section CoordPredicates

/-- Quantitative $\delta$-equidistribution of a coordinate sequence $g : \mathbb{Z} \to
\mathbb{R}^d$ on $\{1, \dots, N\}$ with respect to the Malcev coordinate structure constants $c$
and unit-cube Haar measure on $[0, 1]^d$, against all continuous, right-$\mathbb{Z}^d$-periodic,
bounded, globally left-Malcev-Lipschitz observables. -/
def IsCoordEquidistributed {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (δ : ℝ) (N : ℕ) (g : ℤ → Fin d → ℝ) : Prop :=
  ∀ (F : (Fin d → ℝ) → ℂ) (B L : ℝ), 0 ≤ B → 0 ≤ L →
    Continuous F → IsRightIntPeriodic c F → (∀ x, ‖F x‖ ≤ B) → IsLeftMalcevLip c L F →
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
      ∫ u, F u ∂AddCircle.unitCubeMeasure d‖ ≤ δ * (B + L)

lemma isCoordEquidistributed_def {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (δ : ℝ) (N : ℕ) (g : ℤ → Fin d → ℝ) :
    IsCoordEquidistributed c δ N g =
      (∀ (F : (Fin d → ℝ) → ℂ) (B L : ℝ), 0 ≤ B → 0 ≤ L →
        Continuous F → IsRightIntPeriodic c F → (∀ x, ‖F x‖ ≤ B) → IsLeftMalcevLip c L F →
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
          ∫ u, F u ∂AddCircle.unitCubeMeasure d‖ ≤ δ * (B + L)) := by
  rfl

@[simp, grind =]
theorem isCoordEquidistributed_iff {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (δ : ℝ) (N : ℕ) (g : ℤ → Fin d → ℝ) :
    IsCoordEquidistributed c δ N g ↔
      ∀ (F : (Fin d → ℝ) → ℂ) (B L : ℝ), 0 ≤ B → 0 ≤ L →
        Continuous F → IsRightIntPeriodic c F → (∀ x, ‖F x‖ ≤ B) → IsLeftMalcevLip c L F →
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
          ∫ u, F u ∂AddCircle.unitCubeMeasure d‖ ≤ δ * (B + L) := by
  rw [isCoordEquidistributed_def]

/-- Upward monotonicity of `IsCoordEquidistributed` in the equidistribution tolerance $\delta$. -/
theorem IsCoordEquidistributed.mono {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    {δ₁ δ₂ : ℝ} {N : ℕ} {g : ℤ → Fin d → ℝ}
    (h : IsCoordEquidistributed c δ₁ N g) (hδ : δ₁ ≤ δ₂) :
    IsCoordEquidistributed c δ₂ N g :=
  fun F B L hB hL hcont hper hbd hlip ↦
    (h F B L hB hL hcont hper hbd hlip).trans
      (mul_le_mul_of_nonneg_right hδ (add_nonneg hB hL))

/-- Total quantitative $\delta$-equidistribution of a coordinate sequence
$g : \mathbb{Z} \to \mathbb{R}^d$ on $\{1, \dots, N\}$: the restriction of $g$ to every arithmetic
progression $m \mapsto n_0 + m r$ ($1 \le m \le L$) contained in $\{1, \dots, N\}$ with step
$r \ge 1$ and length $L \ge \max(1, \delta N)$ is coordinate $\delta$-equidistributed. -/
def IsCoordTotallyEquidistributed {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (δ : ℝ) (N : ℕ) (g : ℤ → Fin d → ℝ) : Prop :=
  ∀ (n₀ : ℤ) (r L : ℕ), 1 ≤ r → 1 ≤ L → δ * (N : ℝ) ≤ (L : ℝ) →
    (∀ m ∈ Finset.Icc 1 L,
      (1 : ℤ) ≤ n₀ + (m : ℤ) * (r : ℤ) ∧ n₀ + (m : ℤ) * (r : ℤ) ≤ (N : ℤ)) →
    IsCoordEquidistributed c δ L (fun m ↦ g (n₀ + m * (r : ℤ)))

lemma isCoordTotallyEquidistributed_def {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (δ : ℝ) (N : ℕ) (g : ℤ → Fin d → ℝ) :
    IsCoordTotallyEquidistributed c δ N g =
      (∀ (n₀ : ℤ) (r L : ℕ), 1 ≤ r → 1 ≤ L → δ * (N : ℝ) ≤ (L : ℝ) →
        (∀ m ∈ Finset.Icc 1 L,
          (1 : ℤ) ≤ n₀ + (m : ℤ) * (r : ℤ) ∧ n₀ + (m : ℤ) * (r : ℤ) ≤ (N : ℤ)) →
        IsCoordEquidistributed c δ L (fun m ↦ g (n₀ + m * (r : ℤ)))) := by
  rfl

@[simp, grind =]
theorem isCoordTotallyEquidistributed_iff {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (δ : ℝ) (N : ℕ) (g : ℤ → Fin d → ℝ) :
    IsCoordTotallyEquidistributed c δ N g ↔
      ∀ (n₀ : ℤ) (r L : ℕ), 1 ≤ r → 1 ≤ L → δ * (N : ℝ) ≤ (L : ℝ) →
        (∀ m ∈ Finset.Icc 1 L,
          (1 : ℤ) ≤ n₀ + (m : ℤ) * (r : ℤ) ∧ n₀ + (m : ℤ) * (r : ℤ) ≤ (N : ℤ)) →
        IsCoordEquidistributed c δ L (fun m ↦ g (n₀ + m * (r : ℤ))) := by
  rw [isCoordTotallyEquidistributed_def]

/-- Upward monotonicity of `IsCoordTotallyEquidistributed` in the tolerance $\delta$. -/
theorem IsCoordTotallyEquidistributed.mono {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    {δ₁ δ₂ : ℝ} {N : ℕ} {g : ℤ → Fin d → ℝ}
    (h : IsCoordTotallyEquidistributed c δ₁ N g) (hδ : δ₁ ≤ δ₂) :
    IsCoordTotallyEquidistributed c δ₂ N g :=
  fun n₀ r L hr hL hlen hprog ↦
    (h n₀ r L hr hL (le_trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg N)) hlen)
      hprog).mono hδ

/-- Total coordinate $\delta$-equidistribution implies standard coordinate
$\delta$-equidistribution on $\{1, \dots, N\}$ whenever $\delta \le 1$ and $N \ge 1$
(via $n_0 = 0$, $r = 1$, $L = N$). -/
theorem IsCoordTotallyEquidistributed.isCoordEquidistributed
    {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ} {δ : ℝ} {N : ℕ} {g : ℤ → Fin d → ℝ}
    (h : IsCoordTotallyEquidistributed c δ N g) (hδ1 : δ ≤ 1) (hN : 1 ≤ N) :
    IsCoordEquidistributed c δ N g := by
  have h1 := h 0 1 N le_rfl hN
    (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) fun m hm ↦ by
      have hmb := Finset.mem_Icc.mp hm; constructor <;> omega
  simpa only [Nat.cast_one, mul_one, zero_add] using h1

end CoordPredicates

/-! ### Section 2: Coordinate-Level Total Equidistribution Dichotomy -/

section CoordTotalDichotomy

private lemma progression_bounds_of_two_le {N r L : ℕ} {Q δ : ℝ} {n₀ : ℤ}
    (hr1 : 1 ≤ r) (hL2 : 2 ≤ L) (hQ2 : 2 ≤ Q) (hδ0 : 0 < δ) (hδN : δ * (N : ℝ) ≤ (L : ℝ))
    (hprog : ∀ m ∈ Finset.Icc 1 L,
      (1 : ℤ) ≤ n₀ + (m : ℤ) * (r : ℤ) ∧ n₀ + (m : ℤ) * (r : ℤ) ≤ (N : ℤ)) :
    L ≤ N ∧ n₀.natAbs ≤ N ∧ (r : ℝ) ≤ Q / δ ∧ (N : ℝ) / (L : ℝ) ≤ Q / δ := by
  have hL1 : 1 ≤ L := by omega
  have hm1 := hprog 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩)
  have hmL := hprog L (Finset.mem_Icc.mpr ⟨hL1, le_rfl⟩)
  simp only [Nat.cast_one, one_mul] at hm1
  have hspan_int : ((L - 1 : ℕ) : ℤ) * (r : ℤ) ≤ (N : ℤ) - 1 := by
    rw [show ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 by omega]; nlinarith [hm1.1, hmL.2]
  have hspan_nat : (L - 1) * r ≤ N - 1 := by
    have h1 : (((L - 1) * r : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by simpa [Nat.cast_mul] using hspan_int
    omega
  have hLN : L ≤ N := by
    have : L - 1 ≤ (L - 1) * r := Nat.le_mul_of_pos_right _ (by omega); omega
  have hr_le_N : r ≤ N - 1 := by
    have : r ≤ (L - 1) * r := Nat.le_mul_of_pos_left _ (by omega); omega
  have hn₀_abs : n₀.natAbs ≤ N := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hspan_real : ((L : ℝ) - 1) * (r : ℝ) ≤ (N : ℝ) := by
    have h1 : (((L - 1 : ℕ) : ℝ)) * (r : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast hspan_int
    rw [Nat.cast_sub hL1, Nat.cast_one] at h1; linarith
  have hr_le_R : (r : ℝ) ≤ Q / δ := by
    have hL_half : (L : ℝ) ≤ 2 * ((L : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      linarith
    have hLr_le : (L : ℝ) * (r : ℝ) ≤ 2 * (N : ℝ) := by
      calc (L : ℝ) * (r : ℝ)
        _ ≤ (2 * ((L : ℝ) - 1)) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hL_half (Nat.cast_nonneg r)
        _ = 2 * (((L : ℝ) - 1) * (r : ℝ)) := by ring
        _ ≤ 2 * (N : ℝ) := by linarith
    have hδr_le : δ * (r : ℝ) ≤ 2 := le_of_mul_le_mul_right (by
      calc δ * (r : ℝ) * (L : ℝ) = δ * ((L : ℝ) * (r : ℝ)) := by ring
        _ ≤ δ * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hLr_le hδ0.le
        _ = 2 * (δ * (N : ℝ)) := by ring
        _ ≤ 2 * (L : ℝ) := mul_le_mul_of_nonneg_left hδN (by norm_num)) hL_pos
    exact ((le_div_iff₀ hδ0).mpr (by linarith)).trans (div_le_div_of_nonneg_right hQ2 hδ0.le)
  have hNL_le_R : (N : ℝ) / (L : ℝ) ≤ Q / δ := by
    rw [div_le_div_iff₀ hL_pos hδ0]
    calc (N : ℝ) * δ = δ * (N : ℝ) := mul_comm _ _
      _ ≤ (L : ℝ) := hδN
      _ ≤ Q * (L : ℝ) := le_mul_of_one_le_left hL_pos.le (by linarith)
  exact ⟨hLN, hn₀_abs, hr_le_R, hNL_le_R⟩

private lemma exists_binomPoly_of_coordPolySeq {s d : ℕ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} {g : ℤ → Fin d → ℝ}
    (hdeg : ∀ r : Fin d, deg r ≤ s) (hg : IsCoordPolySeq deg c g) (k : Fin d → ℤ) :
    ∃ α : ℕ → AddCircle (1 : ℝ), ∀ n : ℤ,
      ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ)) =
        AddCircle.binomPoly s α n := by
  obtain ⟨Pg, hPg_deg, hPg_ev⟩ := hg
  have hPk_deg : (∑ r : Fin d, Polynomial.C (k r : ℝ) * Pg r).natDegree ≤ s :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((hPg_deg r).2.trans (hdeg r))
  obtain ⟨γ, hγ⟩ := exists_binom_coeffs_of_natDegree_le hPk_deg
  refine ⟨fun j ↦ (γ j : AddCircle (1 : ℝ)), fun n ↦ ?_⟩
  have hreal : ∑ r : Fin d, (k r : ℝ) * g n r =
      ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * γ j := by
    rw [← hγ n, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      congrFun (hPg_ev n) r]
  rw [hreal, AddCircle.binomPoly_def]
  have hmk_sum : ∀ (S : Finset ℕ) (φ : ℕ → ℝ),
      ((∑ j ∈ S, φ j : ℝ) : AddCircle (1 : ℝ)) =
        ∑ j ∈ S, ((φ j : ℝ) : AddCircle (1 : ℝ)) :=
    fun S φ ↦ map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) φ S
  rw [hmk_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((_ : ℝ) : AddCircle (1 : ℝ)) =
    Ring.choose n j • ((γ j : ℝ) : AddCircle (1 : ℝ))
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

/-- **Uniform Coordinate Total Equidistribution Dichotomy**: for every step $s \ge 1$ and
dimension $d \ge 1$, there exists a uniform exponent $C \ge 1$ depending only on $(s, d)$ such
that every coordinate polynomial sequence $g$ of weighted degree profile `deg` is either totally
coordinate $\delta$-equidistributed on $\{1, \dots, N\}$ or admits a nonzero coordinate horizontal
character $k \in \mathbb{Z}^d$ with $|k_r| \le (Q / \delta)^C$ and
$\|k \cdot g\|_{C^\infty[N]} \le (Q / \delta)^C$. -/
theorem coord_malcev_total_dichotomy (s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (deg : Fin d → ℕ), (∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) → Monotone deg →
        ∀ (Q δ : ℝ) (N : ℕ) (c : Fin d → Fin d → Fin d → ℝ) (g : ℤ → Fin d → ℝ),
          IsCoordMalcev s d Q deg c → IsCoordLattice c → IsCoordPolySeq deg c g →
          0 < δ → δ ≤ 1 → 1 ≤ N →
          IsCoordTotallyEquidistributed c δ N g ∨
            ∃ k : Fin d → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
              (∀ r : Fin d, |(k r : ℝ)| ≤ (Q / δ) ^ C) ∧
              AddCircle.smoothnessNorm s N
                (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
                (Q / δ) ^ C := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := coord_malcev_dichotomy_uniform s d hs hd
  let E₁ : ℕ := Nat.ceil (max ((s + 1 : ℝ) * ((s + 2 : ℝ) ^ s)) 1)
  let E₂ : ℕ := Nat.ceil (max (4 * ((s : ℝ) + 1)) 1)
  let E_sm : ℕ := E₁ + s + s * (2 * s + 1) * (E₂ + 1) + C₀
  let C : ℕ := max (max 1 s) (max (s * s + C₀) E_sm)
  refine ⟨C, le_trans (le_max_left 1 s) (le_max_left _ _),
    fun deg hdeg hmono Q δ N c g hc hlat hg hδ0 hδ1 hN ↦ ?_⟩
  by_cases htot : IsCoordTotallyEquidistributed c δ N g
  · exact Or.inl htot
  · right
    set R : ℝ := Q / δ
    have hQ2 : 2 ≤ Q := hc.2.2.1
    have hR2 : 2 ≤ R := (le_div_iff₀ hδ0).mpr (by linarith)
    have hR1 : 1 ≤ R := by linarith
    rw [isCoordTotallyEquidistributed_iff] at htot; push Not at htot
    obtain ⟨n₀, r, L, hr1, hL1, hδN, hprog, hnot_eq⟩ := htot
    by_cases hL2 : 2 ≤ L
    · rw [isCoordEquidistributed_iff] at hnot_eq; push Not at hnot_eq
      obtain ⟨F, B, L_F, hB0, hLF0, hF_cont, hF_per, hF_bd, hF_lip, hfail⟩ := hnot_eq
      obtain ⟨hLN, hn₀_abs, hr_le_R, hNL_le_R⟩ :=
        progression_bounds_of_two_le hr1 hL2 hQ2 hδ0 hδN hprog
      let g' : ℤ → Fin d → ℝ := fun m ↦ g (n₀ + m * (r : ℤ))
      have hg' : IsCoordPolySeq deg c g' := by
        rw [show g' = fun m ↦ g ((r : ℤ) * m + n₀) from
          funext fun m ↦ by dsimp [g']; congr 1; ring]
        exact hg.comp_affine (r : ℤ) n₀
      obtain ⟨k₀, hk₀_ne, hk₀_char, hk₀_bd, hk₀_sm⟩ :=
        (hC₀ deg hdeg hmono).apply hc hlat hg' hδ0 hδ1 hL1 hB0 hLF0
          hF_cont hF_per hF_bd hF_lip hfail
      obtain ⟨α, hα⟩ := exists_binomPoly_of_coordPolySeq (fun j ↦ (hdeg j).2) hg k₀
      have hQ_pb : AddCircle.smoothnessNorm s L
          (fun m ↦ AddCircle.binomPoly s α (n₀ + m * (r : ℤ)) + 0) ≤ R ^ C₀ := by
        simpa only [add_zero, ← hα] using hk₀_sm
      have hpb := AddCircle.smoothnessNorm_progression_pullback
        hs hr1 hL1 hLN hn₀_abs α 0 (by positivity) hQ_pb
      let k : Fin d → ℤ := fun j ↦ ((r ^ (s * s) : ℕ) : ℤ) * k₀ j
      have hk_ne : k ≠ 0 := fun h0 ↦ hk₀_ne <| funext fun j ↦
        (mul_eq_zero.mp (congrFun h0 j)).resolve_left
          (Int.natCast_ne_zero.mpr (pow_ne_zero _ (by omega)))
      have hk_char : IsCoordHorizChar c k := hk₀_char.smul ((r ^ (s * s) : ℕ) : ℤ)
      have hk_bd (j : Fin d) : |(k j : ℝ)| ≤ R ^ C := by
        have hle : s * s + C₀ ≤ C := (le_max_left (s * s + C₀) E_sm).trans (le_max_right _ _)
        calc |(k j : ℝ)| = (r : ℝ) ^ (s * s) * |(k₀ j : ℝ)| := by
              dsimp only [k]
              rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, abs_mul,
                abs_of_nonneg (by positivity)]
          _ ≤ R ^ (s * s) * R ^ C₀ :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_R _)
                (hk₀_bd j) (abs_nonneg _) (by positivity)
          _ = R ^ (s * s + C₀) := (pow_add R (s * s) C₀).symm
          _ ≤ R ^ C := pow_le_pow_right₀ hR1 hle
      have hk_sm : AddCircle.smoothnessNorm s N
          (fun n ↦ ((∑ j : Fin d, (k j : ℝ) * g n j : ℝ) : AddCircle (1 : ℝ))) ≤ R ^ C := by
        have hfun : (fun n : ℤ ↦ ((∑ j : Fin d, (k j : ℝ) * g n j : ℝ) : AddCircle (1 : ℝ))) =
            fun n : ℤ ↦ (r ^ (s * s)) • AddCircle.binomPoly s α n := funext fun n ↦ by
          rw [← hα n, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [k]; push_cast; ring
        rw [hfun]
        have h1 : (s + 1 : ℝ) * ((s + 2 : ℝ) ^ s) ≤ R ^ E₁ := le_pow_nat_ceil_max hR2
        have h2 : ((N : ℝ) / (L : ℝ)) ^ s ≤ R ^ s :=
          pow_le_pow_left₀ (by positivity) hNL_le_R s
        have h3 : (((4 * (s + 1) * r : ℕ) : ℝ) ^ (2 * s + 1)) ^ s ≤
            R ^ (s * (2 * s + 1) * (E₂ + 1)) := by
          have h4sr : ((4 * (s + 1) * r : ℕ) : ℝ) ≤ R ^ (E₂ + 1) := by
            have hcast : ((4 * (s + 1) * r : ℕ) : ℝ) = (4 * ((s : ℝ) + 1)) * (r : ℝ) := by
              push_cast; ring
            rw [hcast, pow_succ]
            exact mul_le_mul (le_pow_nat_ceil_max hR2) hr_le_R
              (Nat.cast_nonneg r) (by positivity)
          calc (((4 * (s + 1) * r : ℕ) : ℝ) ^ (2 * s + 1)) ^ s
            _ ≤ ((R ^ (E₂ + 1)) ^ (2 * s + 1)) ^ s :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h4sr _) s
            _ = R ^ (s * (2 * s + 1) * (E₂ + 1)) := by
                rw [← pow_mul, ← pow_mul]; congr 1; ring
        have hle : E_sm ≤ C := (le_max_right (s * s + C₀) E_sm).trans (le_max_right _ _)
        calc AddCircle.smoothnessNorm s N (fun n ↦ (r ^ (s * s)) • AddCircle.binomPoly s α n)
          _ ≤ ((s + 1 : ℝ) * ((s + 2 : ℝ) ^ s)) * ((N : ℝ) / (L : ℝ)) ^ s *
                (((4 * (s + 1) * r : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * R ^ C₀ := hpb
          _ ≤ R ^ E₁ * R ^ s * R ^ (s * (2 * s + 1) * (E₂ + 1)) * R ^ C₀ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
                  (by positivity) (by positivity)) (by positivity)
          _ = R ^ E_sm := by rw [← pow_add, ← pow_add, ← pow_add]
          _ ≤ R ^ C := pow_le_pow_right₀ hR1 hle
      exact ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩
    · have hL_eq : L = 1 := by omega
      have hN_le_R : (N : ℝ) ≤ R := by
        rw [hL_eq, Nat.cast_one] at hδN
        have h1 : (N : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) hδ0.le)
      obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ := small_N_coord_obstruction hc hN g
      refine ⟨k, hk_ne, hk_char, fun j ↦ (hk_bd j).trans (one_le_pow₀ hR1), ?_⟩
      have hs_le_C : s ≤ C := (le_max_right 1 s).trans (le_max_left _ _)
      exact hk_sm.trans ((pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_R s).trans
        (pow_le_pow_right₀ hR1 hs_le_C))

end CoordTotalDichotomy

/-! ### Section 3: Lie-Group Total Equidistribution and Orbit Dichotomy Predicates -/

section LiePredicates

/-- Total quantitative $\delta$-equidistribution of $(g(n)\Gamma)_{n=1}^N$ in $(G/\Gamma, \mu)$:
the subsequence $(g(n_0 + m r)\Gamma)_{m=1}^L$ is quantitatively $\delta$-equidistributed for
every arithmetic progression $m \mapsto n_0 + m r$ ($1 \le m \le L$) contained in
$\{1, \dots, N\}$ with step $r \ge 1$ and length $L \ge \max(1, \delta N)$. -/
def IsTotallyQuantitativelyEquidistributed {G : Type*} [Group G] [PseudoMetricSpace G]
    (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))
    (δ : ℝ) (N : ℕ) (g : ℤ → G) : Prop :=
  ∀ (n₀ : ℤ) (r L : ℕ), 1 ≤ r → 1 ≤ L → δ * (N : ℝ) ≤ (L : ℝ) →
    (∀ m ∈ Finset.Icc 1 L,
      (1 : ℤ) ≤ n₀ + (m : ℤ) * (r : ℤ) ∧ n₀ + (m : ℤ) * (r : ℤ) ≤ (N : ℤ)) →
    IsQuantitativelyEquidistributed Γ μ δ L (fun m ↦ g (n₀ + m * (r : ℤ)))

lemma isTotallyQuantitativelyEquidistributed_def {G : Type*} [Group G] [PseudoMetricSpace G]
    (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))
    (δ : ℝ) (N : ℕ) (g : ℤ → G) :
    IsTotallyQuantitativelyEquidistributed Γ μ δ N g =
      (∀ (n₀ : ℤ) (r L : ℕ), 1 ≤ r → 1 ≤ L → δ * (N : ℝ) ≤ (L : ℝ) →
        (∀ m ∈ Finset.Icc 1 L,
          (1 : ℤ) ≤ n₀ + (m : ℤ) * (r : ℤ) ∧ n₀ + (m : ℤ) * (r : ℤ) ≤ (N : ℤ)) →
        IsQuantitativelyEquidistributed Γ μ δ L (fun m ↦ g (n₀ + m * (r : ℤ)))) := by
  rfl

@[simp, grind =]
theorem isTotallyQuantitativelyEquidistributed_iff {G : Type*} [Group G] [PseudoMetricSpace G]
    (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))
    (δ : ℝ) (N : ℕ) (g : ℤ → G) :
    IsTotallyQuantitativelyEquidistributed Γ μ δ N g ↔
      ∀ (n₀ : ℤ) (r L : ℕ), 1 ≤ r → 1 ≤ L → δ * (N : ℝ) ≤ (L : ℝ) →
        (∀ m ∈ Finset.Icc 1 L,
          (1 : ℤ) ≤ n₀ + (m : ℤ) * (r : ℤ) ∧ n₀ + (m : ℤ) * (r : ℤ) ≤ (N : ℤ)) →
        IsQuantitativelyEquidistributed Γ μ δ L (fun m ↦ g (n₀ + m * (r : ℤ))) := by
  rw [isTotallyQuantitativelyEquidistributed_def]

/-- Upward monotonicity of `IsTotallyQuantitativelyEquidistributed` in the tolerance $\delta$. -/
theorem IsTotallyQuantitativelyEquidistributed.mono {G : Type*} [Group G] [PseudoMetricSpace G]
    {Γ : Subgroup G} [MeasurableSpace (G ⧸ Γ)] {μ : Measure (G ⧸ Γ)}
    {δ₁ δ₂ : ℝ} {N : ℕ} {g : ℤ → G}
    (h : IsTotallyQuantitativelyEquidistributed Γ μ δ₁ N g) (hδ : δ₁ ≤ δ₂) :
    IsTotallyQuantitativelyEquidistributed Γ μ δ₂ N g :=
  fun n₀ r L hr hL hlen hprog Φ hΦ ↦
    (h n₀ r L hr hL (le_trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg N)) hlen)
      hprog Φ hΦ).trans (mul_le_mul_of_nonneg_right hδ (cosetLipNorm_nonneg Γ Φ))

/-- Total quantitative $\delta$-equidistribution implies standard quantitative
$\delta$-equidistribution on $\{1, \dots, N\}$ whenever $\delta \le 1$ and $N \ge 1$. -/
theorem IsTotallyQuantitativelyEquidistributed.isQuantitativelyEquidistributed
    {G : Type*} [Group G] [PseudoMetricSpace G]
    {Γ : Subgroup G} [MeasurableSpace (G ⧸ Γ)] {μ : Measure (G ⧸ Γ)}
    {δ : ℝ} {N : ℕ} {g : ℤ → G}
    (h : IsTotallyQuantitativelyEquidistributed Γ μ δ N g) (hδ1 : δ ≤ 1) (hN : 1 ≤ N) :
    IsQuantitativelyEquidistributed Γ μ δ N g := by
  have h1 := h 0 1 N le_rfl hN
    (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) fun m hm ↦ by
      have hmb := Finset.mem_Icc.mp hm
      constructor <;> omega
  simpa only [Nat.cast_one, mul_one, zero_add] using h1

/-- Quantitative total polynomial orbit dichotomy at Malcev complexity $Q$ and exponent $A$: for
every $\delta \in (0, 1/2)$, $N \ge 1$, and $g \in \mathrm{poly}(\mathbb{Z}, F)$, either
$(g(n)\Gamma)_{n=1}^N$ is totally $\delta$-equidistributed in $(G/\Gamma, \mu)$ or there exists a
horizontal character $\eta : G \to \mathbb{R}/\mathbb{Z}$ with
$0 < \|\eta\|_{\mathcal{X}} \le (Q/\delta)^A$ and
$\|\eta \circ g\|_{C^\infty[N]} \le (Q/\delta)^A$. -/
def HasTotalOrbitDichotomy {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ))
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (Q A : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → G,
    Group.IsPolySeq F g →
    IsTotallyQuantitativelyEquidistributed Γ μ δ N g ∨
      ∃ η : G → AddCircle (1 : ℝ),
        IsHorizontalCharacter Γ η ∧
          0 < malcevCharModulus X η ∧
          (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A ∧
          AddCircle.smoothnessNorm s N (η ∘ g) ≤ (Q / δ) ^ A

lemma hasTotalOrbitDichotomy_def {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ))
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (Q A : ℝ) :
    HasTotalOrbitDichotomy s F Γ μ X Q A =
      (∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → G,
        Group.IsPolySeq F g →
        IsTotallyQuantitativelyEquidistributed Γ μ δ N g ∨
          ∃ η : G → AddCircle (1 : ℝ),
            IsHorizontalCharacter Γ η ∧
              0 < malcevCharModulus X η ∧
              (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A ∧
              AddCircle.smoothnessNorm s N (η ∘ g) ≤ (Q / δ) ^ A) := by
  rfl

@[simp, grind =]
theorem hasTotalOrbitDichotomy_iff {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)]
    (μ : Measure (G ⧸ Γ))
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (Q A : ℝ) :
    HasTotalOrbitDichotomy s F Γ μ X Q A ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → G,
        Group.IsPolySeq F g →
        IsTotallyQuantitativelyEquidistributed Γ μ δ N g ∨
          ∃ η : G → AddCircle (1 : ℝ),
            IsHorizontalCharacter Γ η ∧
              0 < malcevCharModulus X η ∧
              (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A ∧
              AddCircle.smoothnessNorm s N (η ∘ g) ≤ (Q / δ) ^ A := by
  rw [hasTotalOrbitDichotomy_def]

/-- Every filtered Malcev nilmanifold satisfying the total orbit dichotomy also satisfies the
single-scale orbit dichotomy at the same complexity $Q$ and exponent $A$. -/
theorem HasTotalOrbitDichotomy.hasSingleScaleOrbitDichotomy {d : ℕ} {G : Type*} [Group G]
    [MetricSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {s : ℕ} {F : ℕ → Subgroup G} {Γ : Subgroup G} [MeasurableSpace (G ⧸ Γ)]
    {μ : Measure (G ⧸ Γ)}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)} {Q A : ℝ}
    (h : HasTotalOrbitDichotomy s F Γ μ X Q A) :
    HasSingleScaleOrbitDichotomy s F Γ μ X Q A := by
  rw [hasSingleScaleOrbitDichotomy_iff]
  intro δ hδ0 hδhalf N hN g hg
  rcases (hasTotalOrbitDichotomy_iff s F Γ μ X Q A).mp h δ hδ0 hδhalf N hN g hg with
    htot | hobstr
  · exact Or.inl (htot.isQuantitativelyEquidistributed (by linarith) hN)
  · exact Or.inr hobstr

end LiePredicates

/-! ### Section 4: Green–Tao Total Nilmanifold Equidistribution Theorem and Corollaries -/

section MainTheorem

universe u

/-- **Green–Tao Total Quantitative Nilmanifold Equidistribution Theorem**: for every step
$s \ge 1$ and dimension $d \ge 1$, there exists a uniform exponent $A \ge 1$ depending only on
$(s, d)$ such that every $d$-dimensional, $s$-step filtered Malcev nilmanifold
$(G/\Gamma, F, \mathcal{X})$ of complexity at most $Q$ satisfies the total quantitative polynomial
orbit dichotomy `HasTotalOrbitDichotomy` at exponent $A$. -/
theorem green_tao_total_equidistribution {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (Q : ℝ) (G : Type u) [Group G] [MetricSpace G]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
        (F : ℕ → Subgroup G) (Γ : Subgroup G)
        [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
        (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)),
        HasMalcevComplexityAtMost s F Γ X Q →
        HasTotalOrbitDichotomy s F Γ μ X Q A := by
  obtain ⟨C, hC1, hC⟩ := coord_malcev_total_dichotomy s d hs hd
  let A : ℝ := ((2 * C : ℕ) : ℝ)
  have hA1 : 1 ≤ A := by dsimp only [A]; exact_mod_cast (by omega : 1 ≤ 2 * C)
  refine ⟨A, hA1, ?_⟩
  intro Q G _ _ _ _ F Γ _ _ μ _ _ X hcomp
  rw [hasTotalOrbitDichotomy_iff]
  intro δ hδ0 hδhalf N hN g hg
  by_cases htot : IsTotallyQuantitativelyEquidistributed Γ μ δ N g
  · exact Or.inl htot
  · right
    rw [isTotallyQuantitativelyEquidistributed_iff] at htot; push Not at htot
    obtain ⟨n₀, r, L, hr1, hL1, hδN, hprog, hnot_eq⟩ := htot
    rw [isQuantitativelyEquidistributed_iff] at hnot_eq; push Not at hnot_eq
    obtain ⟨Φ, hΦ, hfail⟩ := hnot_eq
    obtain ⟨deg, hcm, hfilt⟩ := exists_isCoordMalcev_of_hasMalcevComplexityAtMost hcomp
    have hX := hcomp.1
    have hlat := isCoordLattice_malcevStructConst hX hcm.strict
    have hg_c : IsCoordPolySeq deg (malcevStructConst X) (malcevPsi hX ∘ g) :=
      (isPolySeq_iff_isCoordPolySeq hcomp hcm hfilt g).mp hg
    have hinv := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hΦ_cont : Continuous Φ := hΦ.continuous hinv
    let F_c : (Fin d → ℝ) → ℂ := fun t ↦ Φ (QuotientGroup.mk (malcevCoordInv X t))
    have hFc_cont : Continuous F_c :=
      hΦ_cont.comp (continuous_quotient_mk'.comp (continuous_malcevCoordInv X))
    have hFc_per : IsRightIntPeriodic (malcevStructConst X) F_c :=
      coset_pullback_right_periodic hX hcm.strict Φ
    let M_L : ℝ := cosetLipNorm Γ Φ
    have hML0 : 0 ≤ M_L := cosetLipNorm_nonneg Γ Φ
    have hFc_bd : ∀ t, ‖F_c t‖ ≤ M_L := fun t ↦ norm_apply_le_cosetLipNorm Γ hΦ _
    have hFc_lip : IsLeftMalcevLip (malcevStructConst X) M_L F_c :=
      norm_coset_pullback_malcevMul_sub_le hcomp hΦ
    have hδ'0 : 0 < δ / 2 := by linarith
    have hδ'1 : δ / 2 ≤ 1 := by linarith
    have hnot_ctot :
        ¬ IsCoordTotallyEquidistributed (malcevStructConst X) (δ / 2) N (malcevPsi hX ∘ g) := by
      intro hctot
      have hδ'N : (δ / 2) * (N : ℝ) ≤ (L : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have heq_c := hctot n₀ r L hr1 hL1 hδ'N hprog F_c M_L M_L hML0 hML0
        hFc_cont hFc_per hFc_bd hFc_lip
      rw [show (δ / 2) * (M_L + M_L) = δ * M_L by ring,
        ← integral_quotient_eq_unitCubeMeasure (μ := μ) hcomp hΦ_cont] at heq_c
      have hsum :
          ∑ m ∈ Finset.Icc 1 L, F_c ((malcevPsi hX ∘ g) (n₀ + (m : ℤ) * (r : ℤ))) =
            ∑ m ∈ Finset.Icc 1 L, Φ (QuotientGroup.mk (g (n₀ + (m : ℤ) * (r : ℤ)))) :=
        Finset.sum_congr rfl fun m _ ↦ by
          dsimp only [F_c, Function.comp_apply]; rw [malcevCoordInv_malcevPsi hX]
      rw [hsum] at heq_c; linarith
    obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
      (hC deg hcm.2.2.2.2.1 hcm.2.2.2.2.2.1 Q (δ / 2) N (malcevStructConst X)
        (malcevPsi hX ∘ g) hcm hlat hg_c hδ'0 hδ'1 hN).resolve_left hnot_ctot
    have hQ2 : (2 : ℝ) ≤ Q := hcomp.2.1
    have hQδ_ge2 : (2 : ℝ) ≤ Q / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hbase : Q / (δ / 2) ≤ (Q / δ) ^ 2 := by
      rw [show Q / (δ / 2) = 2 * (Q / δ) by ring, sq]
      exact mul_le_mul_of_nonneg_right hQδ_ge2 (by positivity)
    have hpow : (Q / (δ / 2)) ^ C ≤ (Q / δ) ^ A := by
      calc (Q / (δ / 2)) ^ C
        _ ≤ ((Q / δ) ^ 2) ^ C := pow_le_pow_left₀ (by positivity) hbase C
        _ = (Q / δ) ^ (2 * C) := by rw [← pow_mul]
        _ = (Q / δ) ^ A := by dsimp only [A]; rw [Real.rpow_natCast]
    let η := coordHorizChar hX k
    have hη_char : IsHorizontalCharacter Γ η :=
      isHorizontalCharacter_coordHorizChar hX hcm.strict hk_char
    have hη_mod : malcevCharModulus X η = Finset.univ.sup fun j : Fin d ↦ (k j).natAbs :=
      malcevCharModulus_coordHorizChar hX k
    have hη_pos : 0 < malcevCharModulus X η := by
      rw [hη_mod]
      have hex : ∃ j : Fin d, k j ≠ 0 := by
        by_contra h; push Not at h; exact hk_ne (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (Int.natAbs_pos.mpr hj₀)
        (Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ j₀))
    have hη_le : (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A := by
      rw [hη_mod]
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
        ⟨⟨0, hX.2.1⟩, Finset.mem_univ _⟩ (fun j : Fin d ↦ (k j).natAbs)
      rw [hj, show ((k j).natAbs : ℝ) = |(k j : ℝ)| by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
      exact (hk_bd j).trans hpow
    have hcomp_eq : η ∘ g =
        fun n ↦ ((∑ j : Fin d, (k j : ℝ) * (malcevPsi hX ∘ g) n j : ℝ) : AddCircle (1 : ℝ)) :=
      rfl
    exact ⟨η, hη_char, hη_pos, hη_le, hcomp_eq ▸ hk_sm.trans hpow⟩

/-- **Total Multidimensional Weyl Polynomial Dichotomy on Tori**: for every $s, d \ge 1$, there
exists $B \ge 1$ such that for every $\delta \in (0, 1/2)$, $N \ge 1$, and vector binomial
polynomial $P(n) = \sum_{j=0}^s \binom{n}{j} \alpha_j$ on $\mathbb{R}^d$, either
$(P(n) \bmod \mathbb{Z}^d)_{n=1}^N$ is totally $\delta$-equidistributed in
$\mathbb{R}^d / \mathbb{Z}^d$ or there exists $k \in \mathbb{Z}^d \setminus \{0\}$ with
$|k_i| \le (\max(d, 2) / \delta)^B$ for all $i$ and
$N^j \|k \cdot \alpha_j\|_{\mathbb{R}/\mathbb{Z}} \le (\max(d, 2) / \delta)^B$ for all
$1 \le j \le s$. -/
theorem weyl_torus_total_dichotomy {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N →
        ∀ α : ℕ → EuclideanSpace ℝ (Fin d),
          IsTotallyQuantitativelyEquidistributed (euclideanIntLattice d) (euclideanTorusHaar d)
            δ N (euclideanBinomPoly s d α) ∨
            ∃ k : Fin d → ℤ, k ≠ 0 ∧
              (∀ i : Fin d, ((k i).natAbs : ℝ) ≤ (max (d : ℝ) 2 / δ) ^ B) ∧
              ∀ j ∈ Finset.Icc 1 s,
                (N : ℝ) ^ j *
                  ‖((∑ i : Fin d, (k i : ℝ) * (α j).ofLp i : ℝ) :
                    AddCircle (1 : ℝ))‖ ≤
                  (max (d : ℝ) 2 / δ) ^ B := by
  obtain ⟨A, hA1, hA⟩ := green_tao_total_equidistribution hs hd
  refine ⟨A, hA1, fun δ hδ0 hδhalf N hN α ↦ ?_⟩
  have hdich := hA (max (d : ℝ) 2) (Multiplicative (EuclideanSpace ℝ (Fin d)))
    (fun n : ℕ ↦ if n ≤ s then ⊤ else ⊥) (euclideanIntLattice d) (euclideanTorusHaar d)
    (euclideanMalcevBasis d) (hasMalcevComplexityAtMost_euclideanTorus hs hd)
  rcases (hasTotalOrbitDichotomy_iff _ _ _ _ _ _ _).mp hdich δ hδ0 hδhalf N hN
      (euclideanBinomPoly s d α) (isPolySeq_euclideanBinomPoly s d α)
    with htot | ⟨η, hη, hmod_pos, hmod_le, hsm_le⟩
  · exact Or.inl htot
  · obtain ⟨k, rfl⟩ := (isHorizontalCharacter_euclideanIntLattice_iff η).mp hη
    refine Or.inr ⟨k, ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
    · rintro rfl; rw [malcevCharModulus_euclideanHorizChar] at hmod_pos; simp at hmod_pos
    · rw [malcevCharModulus_euclideanHorizChar] at hmod_le
      exact (Nat.cast_le.mpr (Finset.le_sup (f := fun r : Fin d ↦ (k r).natAbs)
        (Finset.mem_univ i))).trans hmod_le
    · rw [euclideanHorizChar_comp_euclideanBinomPoly,
        AddCircle.smoothnessNorm_binomPoly] at hsm_le
      exact ((Finset.fold_max_le _).mp hsm_le).2 j hj

/-- Hypothesis-sharpness counterexample for `HasTotalOrbitDichotomy`: negative exponent $A = -1/2$
fails on the $1$-dimensional Euclidean torus $\mathbb{R}/\mathbb{Z}$ at step $1$ and complexity
$2$. -/
theorem not_hasTotalOrbitDichotomy_neg_exponent :
    ¬ HasTotalOrbitDichotomy 1
      (fun n : ℕ ↦
        if n ≤ 1 then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 1)))) else ⊥)
      (euclideanIntLattice 1) (euclideanTorusHaar 1) (euclideanMalcevBasis 1) 2 (-(1 / 2)) :=
  fun h ↦ not_hasSingleScaleOrbitDichotomy_neg_exponent h.hasSingleScaleOrbitDichotomy

end MainTheorem

end QuotientGroup
