module

public import PaperLib.Dynamics.NilfactorGowers.MalcevBridge
public import PaperLib.Dynamics.NilfactorGowers.MalcevInduction

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lie-Group Transfer for Quantitative Nilmanifold Equidistribution and Leibman's Criterion

Transfers the uniform coordinate dichotomy `QuotientGroup.coord_malcev_dichotomy_uniform`
through the adapted Malcev basis bridge (`MalcevBridge`) back to arbitrary filtered Malcev
nilmanifolds $(G / \Gamma, F, \mathcal{X})$ of bounded complexity, establishing both the
quantitative single-scale orbit dichotomy and Leibman's qualitative equidistribution criterion.

## Main declarations

* `QuotientGroup.isCoordLattice_malcevStructConst`: closure of $\mathbb{Z}^d$ under the
  second-kind Malcev coordinate group operations of an adapted Malcev basis.
* `QuotientGroup.exists_singleScale_dichotomy_exponent`: uniform quantitative single-scale
  polynomial orbit dichotomy across all $d$-dimensional, $s$-step filtered Malcev nilmanifolds.
* `QuotientGroup.qualitative_leibman_of_singleScale_dichotomy`: deduction of Leibman's
  qualitative equidistribution criterion from any single-scale orbit dichotomy via Stone–Weierstrass
  coset-Lipschitz density (`Pronilsystem.exists_isCosetLipschitz_uniform_approx`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Manifold Topology

namespace QuotientGroup

/-- The structure constants `malcevStructConst X` of any adapted Malcev basis satisfy the
coordinate lattice axioms `IsCoordLattice`, since $\Gamma = \psi_{\mathcal{X}}^{-1}(\mathbb{Z}^d)$
is a subgroup of $G$. -/
theorem isCoordLattice_malcevStructConst {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0) :
    IsCoordLattice (malcevStructConst X) := by
  constructor
  · intro x y r
    have hx : malcevCoordInv X (fun i ↦ (x i : ℝ)) ∈ Γ := (malcevIntEquiv hX x).property
    have hy : malcevCoordInv X (fun i ↦ (y i : ℝ)) ∈ Γ := (malcevIntEquiv hX y).property
    have hmul : malcevCoordInv X
        (malcevMul (malcevStructConst X) (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ))) ∈ Γ := by
      rw [malcevCoordInv_malcevMul X hstrict]; exact Γ.mul_mem hx hy
    simpa only [malcevPsi_malcevCoordInv hX] using (malcevPsi_mem_lattice_iff hX _).mp hmul r
  · intro x r
    have hx : malcevCoordInv X (fun i ↦ (x i : ℝ)) ∈ Γ := (malcevIntEquiv hX x).property
    have hinv : malcevCoordInv X (malcevInv (malcevStructConst X) (fun i ↦ (x i : ℝ))) ∈ Γ := by
      rw [malcevCoordInv_malcevInv X hstrict]; exact Γ.inv_mem hx
    simpa only [malcevPsi_malcevCoordInv hX] using (malcevPsi_mem_lattice_iff hX _).mp hinv r

/-- **Uniform Quantitative Single-Scale Orbit Dichotomy**: for every step $s \ge 1$ and dimension
$d \ge 1$, there exists a uniform exponent $A \ge 1$ such that every $d$-dimensional, $s$-step
filtered Malcev nilmanifold $(G/\Gamma, F, \mathcal{X})$ of complexity at most $Q$ satisfies the
quantitative single-scale polynomial orbit dichotomy at exponent $A$. -/
theorem exists_singleScale_dichotomy_exponent {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (Q : ℝ) (G : Type) [Group G] [MetricSpace G]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
        (F : ℕ → Subgroup G) (Γ : Subgroup G)
        [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
        (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)),
        HasMalcevComplexityAtMost s F Γ X Q →
        ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → G,
          Group.IsPolySeq F g →
          IsQuantitativelyEquidistributed Γ μ δ N g ∨
            ∃ η : G → AddCircle (1 : ℝ),
              IsHorizontalCharacter Γ η ∧
                0 < malcevCharModulus X η ∧
                (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A ∧
                AddCircle.smoothnessNorm s N (η ∘ g) ≤ (Q / δ) ^ A := by
  obtain ⟨C, hC1, hC⟩ := coord_malcev_dichotomy_uniform s d hs hd
  let A : ℝ := ((2 * C : ℕ) : ℝ)
  have hA1 : 1 ≤ A := by dsimp only [A]; exact_mod_cast (by omega : 1 ≤ 2 * C)
  refine ⟨A, hA1, ?_⟩
  intro Q G _ _ _ _ F Γ _ _ μ _ _ X hcomp δ hδ0 hδhalf N hN g hg
  by_cases heq : IsQuantitativelyEquidistributed Γ μ δ N g
  · exact Or.inl heq
  · right
    rw [isQuantitativelyEquidistributed_iff] at heq
    push Not at heq
    obtain ⟨Φ, hΦ, hfail⟩ := heq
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
    let L : ℝ := cosetLipNorm Γ Φ
    have hL0 : 0 ≤ L := cosetLipNorm_nonneg Γ Φ
    have hFc_bd : ∀ t, ‖F_c t‖ ≤ L := fun t ↦ norm_apply_le_cosetLipNorm Γ hΦ _
    have hFc_lip : IsLeftMalcevLip (malcevStructConst X) L F_c :=
      norm_coset_pullback_malcevMul_sub_le hcomp hΦ
    have hδ'0 : 0 < δ / 2 := by linarith
    have hδ'1 : δ / 2 ≤ 1 := by linarith
    have hfail_c : (δ / 2) * (L + L) <
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F_c ((malcevPsi hX ∘ g) (n : ℤ)) -
          ∫ t, F_c t ∂AddCircle.unitCubeMeasure d‖ := by
      rw [show (δ / 2) * (L + L) = δ * L by ring,
        ← integral_quotient_eq_unitCubeMeasure (μ := μ) hcomp hΦ_cont]
      have hsum : ∑ n ∈ Finset.Icc 1 N, F_c ((malcevPsi hX ∘ g) (n : ℤ)) =
          ∑ n ∈ Finset.Icc 1 N, Φ (QuotientGroup.mk (g (n : ℤ))) :=
        Finset.sum_congr rfl fun n _ ↦ by
          dsimp only [F_c, Function.comp_apply]
          rw [malcevCoordInv_malcevPsi hX]
      rw [hsum]
      exact hfail
    obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
      (hC deg hcm.2.2.2.2.1 hcm.2.2.2.2.2.1).apply hcm hlat hg_c hδ'0 hδ'1 hN hL0 hL0
        hFc_cont hFc_per hFc_bd hFc_lip hfail_c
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
    have hη_mod : malcevCharModulus X η = Finset.univ.sup fun r : Fin d ↦ (k r).natAbs :=
      malcevCharModulus_coordHorizChar hX k
    have hη_pos : 0 < malcevCharModulus X η := by
      rw [hη_mod]
      have hex : ∃ r : Fin d, k r ≠ 0 := by
        by_contra h; push Not at h; exact hk_ne (funext h)
      obtain ⟨r₀, hr₀⟩ := hex
      exact lt_of_lt_of_le (Int.natAbs_pos.mpr hr₀)
        (Finset.le_sup (f := fun r : Fin d ↦ (k r).natAbs) (Finset.mem_univ r₀))
    have hη_le : (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A := by
      rw [hη_mod]
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup Finset.univ
        ⟨⟨0, hX.2.1⟩, Finset.mem_univ _⟩ (fun r : Fin d ↦ (k r).natAbs)
      rw [hr]
      have hcast : ((k r).natAbs : ℝ) = |(k r : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast]
      exact (hk_bd r).trans hpow
    have hcomp_eq : η ∘ g =
        fun n ↦ ((∑ r : Fin d, (k r : ℝ) * (malcevPsi hX ∘ g) n r : ℝ) : AddCircle (1 : ℝ)) := rfl
    exact ⟨η, hη_char, hη_pos, hη_le, hcomp_eq ▸ hk_sm.trans hpow⟩

/-- **Qualitative Leibman Equidistribution Criterion from Single-Scale Dichotomy**: on any
filtered Malcev nilmanifold $(G/\Gamma, F, \mathcal{X})$ of complexity at most $Q$ satisfying
a quantitative single-scale polynomial orbit dichotomy at exponent $A$, a polynomial orbit
$(g(n)\Gamma)_{n \ge 1}$ is qualitatively equidistributed iff every nontrivial horizontal
character $\eta$ has an irrational non-constant binomial coefficient in $\eta \circ g$. -/
theorem qualitative_leibman_of_singleScale_dichotomy
    {s d : ℕ} {Q A : ℝ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {μ : Measure (G ⧸ Γ)} [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q)
    (hdich : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → G,
      Group.IsPolySeq F g →
      IsQuantitativelyEquidistributed Γ μ δ N g ∨
        ∃ η : G → AddCircle (1 : ℝ),
          IsHorizontalCharacter Γ η ∧
            0 < malcevCharModulus X η ∧
            (malcevCharModulus X η : ℝ) ≤ (Q / δ) ^ A ∧
            AddCircle.smoothnessNorm s N (η ∘ g) ≤ (Q / δ) ^ A)
    {g : ℤ → G} (hg : Group.IsPolySeq F g) :
    IsQualitativelyEquidistributed Γ μ g ↔
      ∀ η : G → AddCircle (1 : ℝ), IsHorizontalCharacter Γ η → η ≠ 0 →
        ∃ α : ℕ → AddCircle (1 : ℝ), η ∘ g = AddCircle.binomPoly s α ∧
          ∃ j ∈ Finset.Icc 1 s, AddCircle.IsIrrational (α j) := by
  have hX := hcomp.1
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  obtain ⟨deg, hcm, hfilt⟩ := exists_isCoordMalcev_of_hasMalcevComplexityAtMost hcomp
  obtain ⟨Pg, hPg_wdeg, hPg_eval⟩ := (isPolySeq_iff_isCoordPolySeq hcomp hcm hfilt g).mp hg
  constructor
  · intro heq η hη hη_ne
    obtain ⟨k, hk⟩ := exists_isMalcevCharFreq_of_isHorizontalCharacter hX hη
    have hη_eval (x : G) :
        η x = ((∑ r : Fin d, (k r : ℝ) * malcevPsi hX x r : ℝ) : AddCircle (1 : ℝ)) := by
      conv_lhs => rw [← malcevCoordInv_malcevPsi hX x]
      exact hk (malcevPsi hX x)
    let P : Polynomial ℝ := ∑ r : Fin d, Polynomial.C (k r : ℝ) * Pg r
    have hP_deg : P.natDegree ≤ s :=
      (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun r _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans <|
          (hPg_wdeg r).2.trans (hcm.2.2.2.2.1 r).2
    obtain ⟨a, ha⟩ := exists_binom_coeffs_of_natDegree_le hP_deg
    let α : ℕ → AddCircle (1 : ℝ) := fun j ↦ (a j : AddCircle (1 : ℝ))
    have hηg : η ∘ g = AddCircle.binomPoly s α := by
      funext n
      change η (g n) = AddCircle.binomPoly s α n
      rw [hη_eval (g n), AddCircle.binomPoly_def]
      have hPeval : ∑ r : Fin d, (k r : ℝ) * malcevPsi hX (g n) r = P.eval (n : ℝ) := by
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
        rw [show malcevPsi hX (g n) r = Polynomial.eval (n : ℝ) (Pg r) from
          congrFun (hPg_eval n) r]
      rw [hPeval, ha n, QuotientAddGroup.mk_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    refine ⟨α, hηg, ?_⟩
    by_contra hrat
    push Not at hrat
    have hex_q (j : ℕ) : ∃ q : ℤ, q ≠ 0 ∧ (j ∈ Finset.Icc 1 s → q • α j = 0) := by
      by_cases hj : j ∈ Finset.Icc 1 s
      · have h := hrat j hj
        rw [AddCircle.isIrrational_iff] at h
        push Not at h
        obtain ⟨q, hq0, hq⟩ := h
        exact ⟨q, hq0, fun _ ↦ hq⟩
      · exact ⟨1, one_ne_zero, fun h ↦ absurd h hj⟩
    choose q_of hq_ne hq_zero using hex_q
    let M : ℤ := ∏ j ∈ Finset.Icc 1 s, q_of j
    have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq_ne j
    have hM_kill (j : ℕ) (hj : j ∈ Finset.Icc 1 s) : M • α j = 0 := by
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem q_of hj
      rw [show M = m * q_of j by dsimp only [M]; rw [hm, mul_comm],
        mul_zsmul, hq_zero j hj, zsmul_zero]
    have hM_const (n : ℤ) : M • η (g n) = M • α 0 := by
      have hηgn : η (g n) = AddCircle.binomPoly s α n := congrFun hηg n
      rw [hηgn, AddCircle.binomPoly_def, Finset.sum_range_succ', Ring.choose_zero_right,
        one_smul, smul_add, Finset.smul_sum]
      have hsum0 : ∑ j ∈ Finset.range s, M • (Ring.choose n (j + 1) • α (j + 1)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj' : j + 1 ∈ Finset.Icc 1 s :=
            Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
          rw [← mul_zsmul, mul_comm M, mul_zsmul, hM_kill (j + 1) hj', zsmul_zero]
      rw [hsum0, zero_add]
    have hrel (a b : G) (hab : QuotientGroup.leftRel Γ a b) :
        AddCircle.charExp (M • η a) = AddCircle.charExp (M • η b) := by
      have hγ : a⁻¹ * b ∈ Γ := (QuotientGroup.leftRel_apply).mp hab
      have hab' : η b = η a := by
        have h0 := hη.2.2 _ hγ
        rw [hη.2.1, hη.map_inv] at h0
        exact (neg_add_eq_zero.mp h0).symm
      rw [hab']
    let Φ : G ⧸ Γ → ℂ := fun u ↦ Quotient.liftOn' u (fun x ↦ AddCircle.charExp (M • η x)) hrel
    have hMη_eq (x : G) :
        M • η x = QuotientAddGroup.mk ((M : ℝ) * ∑ r : Fin d, (k r : ℝ) * malcevPsi hX x r) := by
      rw [hη_eval x, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    have hsum_cont : Continuous fun x : G ↦ ∑ r : Fin d, (k r : ℝ) * malcevPsi hX x r := by
      classical
      have haux (S : Finset (Fin d)) :
          Continuous fun x : G ↦ ∑ r ∈ S, (k r : ℝ) * malcevPsi hX x r := by
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert r S hr ih =>
          have hfun : (fun x : G ↦ ∑ i ∈ insert r S, (k i : ℝ) * malcevPsi hX x i) =
              fun x ↦ (k r : ℝ) * malcevPsi hX x r +
                ∑ i ∈ S, (k i : ℝ) * malcevPsi hX x i :=
            funext fun x ↦ Finset.sum_insert hr
          rw [hfun]
          exact (continuous_const.mul ((continuous_apply r).comp
            (continuous_malcevPsi hX hcm.strict))).add ih
      exact haux Finset.univ
    have hΦ_cont : Continuous Φ := by
      refine Continuous.quotient_liftOn' ?_ hrel
      have hfun : (fun x : G ↦ AddCircle.charExp (M • η x)) =
          fun x ↦ AddCircle.charExp
            (QuotientAddGroup.mk ((M : ℝ) * ∑ r : Fin d, (k r : ℝ) * malcevPsi hX x r)) :=
        funext fun x ↦ by rw [hMη_eq x]
      rw [hfun]
      exact AddCircle.continuous_charExp.comp <|
        continuous_quotient_mk'.comp (continuous_const.mul hsum_cont)
    have hk_ne : k ≠ 0 := by
      rintro rfl; apply hη_ne; ext x; rw [hη_eval x]; simp
    have hex_r : ∃ r : Fin d, k r ≠ 0 := by
      by_contra h; push Not at h; exact hk_ne (funext h)
    obtain ⟨r₀, hr₀⟩ := hex_r
    let τ : G := malcevCoordInv X (Pi.single r₀ (1 / (2 * ((M * k r₀ : ℤ) : ℝ))))
    have hMkr : ((M * k r₀ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hM_ne hr₀)
    have hητ : M • η τ = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      dsimp only [τ]
      rw [hk, ← QuotientAddGroup.mk_zsmul]
      congr 1
      rw [Finset.sum_eq_single r₀]
      · simp only [Pi.single_eq_same, zsmul_eq_mul]
        push_cast; field_simp [hMkr]
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    have hcharτ : AddCircle.charExp (M • η τ) = -1 := by
      rw [hητ, AddCircle.charExp_mk,
        show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
          push_cast; ring, Complex.exp_pi_mul_I]
    have hshift_neg (u : G ⧸ Γ) : Φ (τ • u) = -Φ u := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
      change AddCircle.charExp (M • η (τ * x)) = -AddCircle.charExp (M • η x)
      rw [hη.2.1, smul_add, AddCircle.charExp_add, hcharτ, neg_one_mul]
    have hint0 : ∫ u, Φ u ∂μ = 0 := by
      have hpres := (measurePreserving_smul τ μ).integral_comp
        (Homeomorph.smul τ).measurableEmbedding Φ
      simp_rw [hshift_neg] at hpres
      rw [integral_neg] at hpres
      exact CharZero.eq_neg_self_iff.mp hpres.symm
    have htend := heq Φ hΦ_cont
    rw [hint0] at htend
    have hconst (n : ℕ) : Φ (QuotientGroup.mk (g (n : ℤ))) = AddCircle.charExp (M • α 0) := by
      change AddCircle.charExp (M • η (g (n : ℤ))) = _
      rw [hM_const (n : ℤ)]
    have htend_c : Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, Φ (QuotientGroup.mk (g (n : ℤ)))) atTop
        (𝓝 (AddCircle.charExp (M • α 0))) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
        dsimp only; simp_rw [hconst]
        simp [Nat.card_Icc, (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0)]⟩)
    have hnorm1 : ‖AddCircle.charExp (M • α 0)‖ = 1 := AddCircle.norm_charExp _
    rw [tendsto_nhds_unique htend_c htend, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  · intro hirr Φ hΦ_cont
    rw [Metric.tendsto_atTop]
    intro ε hε
    let _ : Γ.IsNilmanifoldLattice s := hX.2.2.2.2.2.2.2.1
    have
      hΓ_closed
      : IsClosed (Γ : Set G) := _root_.Subgroup.IsUniformLattice.isClosed Γ
    let _ : CompactSpace (G ⧸ Γ) :=
      (_root_.Subgroup.IsUniformLattice.t2Space_and_compactSpace_quotient
        Γ).2
    have hinv := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨Ψ, hΨ_cont, hΨ_lip, hΦΨ⟩ :=
      exists_isCosetLipschitz_uniform_approx hinv hΓ_closed ⟨Φ, hΦ_cont⟩
        (show 0 < ε / 4 by positivity)
    let L : ℝ := cosetLipNorm Γ Ψ
    have hL0 : 0 ≤ L := cosetLipNorm_nonneg Γ Ψ
    let δ : ℝ := min (1 / 4) ((ε / 4) / (L + 1))
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδL : δ * L ≤ ε / 4 := by
      calc δ * L ≤ ((ε / 4) / (L + 1)) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL0
        _ ≤ ((ε / 4) / (L + 1)) * (L + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 4 := div_mul_cancel₀ _ (by linarith)
    let M : ℝ := (Q / δ) ^ A
    have hQ0 : 0 ≤ Q := by linarith [hcomp.2.1]
    have hM0 : 0 ≤ M := Real.rpow_nonneg (by positivity) A
    let B : ℤ := ⌈M⌉
    let Box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-B) B
    have hex_N (k : Fin d → ℤ) :
        ∃ N_k : ℕ, k ≠ 0 ∧ IsCoordHorizChar (malcevStructConst X) k →
          ∀ N : ℕ, N_k ≤ N → M < AddCircle.smoothnessNorm s N (coordHorizChar hX k ∘ g) := by
      by_cases hk : k ≠ 0 ∧ IsCoordHorizChar (malcevStructConst X) k
      · have hηk : IsHorizontalCharacter Γ (coordHorizChar hX k) :=
          isHorizontalCharacter_coordHorizChar hX hcm.strict hk.2
        have hηk_ne : coordHorizChar hX k ≠ 0 := by
          rw [← malcevCharModulus_pos_iff hX hηk, malcevCharModulus_coordHorizChar hX k]
          have hex : ∃ r : Fin d, k r ≠ 0 := by
            by_contra h; push Not at h; exact hk.1 (funext h)
          obtain ⟨r₀, hr₀⟩ := hex
          exact lt_of_lt_of_le (Int.natAbs_pos.mpr hr₀)
            (Finset.le_sup (f := fun r : Fin d ↦ (k r).natAbs) (Finset.mem_univ r₀))
        obtain ⟨α, hα, j, hj, hj_irr⟩ := hirr (coordHorizChar hX k) hηk hηk_ne
        have hαj_ne : α j ≠ 0 := fun h0 ↦ hj_irr 1 one_ne_zero (by simp [h0])
        have hαj_pos : 0 < ‖α j‖ := norm_pos_iff.mpr hαj_ne
        refine ⟨Nat.ceil (M / ‖α j‖) + 1, fun _ N hN ↦ ?_⟩
        have hN1 : 1 ≤ N := by omega
        have hN_gt : M / ‖α j‖ < (N : ℝ) := by
          have h1 : M / ‖α j‖ ≤ (Nat.ceil (M / ‖α j‖) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (M / ‖α j‖) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hpow_ge : (N : ℝ) ≤ (N : ℝ) ^ j :=
          le_self_pow₀ (by exact_mod_cast hN1 : (1 : ℝ) ≤ (N : ℝ)) (by omega)
        have hsm_ge : (N : ℝ) ^ j * ‖α j‖ ≤
            AddCircle.smoothnessNorm s N (coordHorizChar hX k ∘ g) := by
          rw [hα, AddCircle.smoothnessNorm_binomPoly]
          exact ((Finset.fold_max_le
            ((Finset.Icc 1 s).fold max 0 fun m ↦ (N : ℝ) ^ m * ‖α m‖)).mp le_rfl).2 j hj
        calc M < (N : ℝ) * ‖α j‖ := (div_lt_iff₀ hαj_pos).mp hN_gt
          _ ≤ (N : ℝ) ^ j * ‖α j‖ := mul_le_mul_of_nonneg_right hpow_ge hαj_pos.le
          _ ≤ AddCircle.smoothnessNorm s N (coordHorizChar hX k ∘ g) := hsm_ge
      · exact ⟨0, fun h ↦ absurd h hk⟩
    choose N_of hN_of using hex_N
    let N₀ : ℕ := max 1 (Box.sup N_of)
    obtain ⟨C_Φ, hC_Φ⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ_cont.continuousOn
    have hΦ_int : Integrable Φ μ :=
      Integrable.of_bound hΦ_cont.aestronglyMeasurable C_Φ
        (ae_of_all _ fun u ↦ hC_Φ u (Set.mem_univ _))
    obtain ⟨C_Ψ, hC_Ψ⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ_cont.continuousOn
    have hΨ_int : Integrable Ψ μ :=
      Integrable.of_bound hΨ_cont.aestronglyMeasurable C_Ψ
        (ae_of_all _ fun u ↦ hC_Ψ u (Set.mem_univ _))
    have hint_diff : ‖∫ u, Ψ u ∂μ - ∫ u, Φ u ∂μ‖ ≤ ε / 4 := by
      rw [← integral_sub hΨ_int hΦ_int]
      calc ‖∫ u, (Ψ u - Φ u) ∂μ‖
        _ ≤ ∫ u, ‖Ψ u - Φ u‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _u, (ε / 4) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun u ↦ by dsimp only; rw [norm_sub_rev]; exact hΦΨ u)
        _ = ε / 4 := by rw [integral_const]; simp [Measure.real]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have heqN : IsQuantitativelyEquidistributed Γ μ δ N g := by
      rcases hdich δ hδ0 hδhalf N hN1 g hg with h | ⟨η, hη, hmod_pos, hmod_le, hsm_le⟩
      · exact h
      · exfalso
        obtain ⟨k, hk⟩ := exists_isMalcevCharFreq_of_isHorizontalCharacter hX hη
        have hk_char := isCoordHorizChar_of_isMalcevCharFreq hcomp hη hk
        have hη_eq : η = coordHorizChar hX k := funext fun x ↦ by
          conv_lhs => rw [← malcevCoordInv_malcevPsi hX x]
          exact hk (malcevPsi hX x)
        have hk_ne : k ≠ 0 := by
          rintro rfl
          rw [malcevCharModulus_of_isMalcevCharFreq hk] at hmod_pos
          simp at hmod_pos
        have hk_box : k ∈ Box := Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr <| by
          rw [malcevCharModulus_of_isMalcevCharFreq hk] at hmod_le
          have hle_M : |(k r : ℝ)| ≤ M := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            exact (Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs)
              (Finset.mem_univ r))).trans hmod_le
          have habs : -(B : ℝ) ≤ (k r : ℝ) ∧ (k r : ℝ) ≤ (B : ℝ) :=
            abs_le.mp (hle_M.trans (Int.le_ceil M))
          exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
        have hN_ge : N_of k ≤ N :=
          (Finset.le_sup (f := N_of) hk_box).trans ((le_max_right _ _).trans hN)
        have hlt := hN_of k ⟨hk_ne, hk_char⟩ N hN_ge
        rw [← hη_eq] at hlt
        linarith
    have havg_Ψ :
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Ψ (QuotientGroup.mk (g (n : ℤ))) - ∫ u, Ψ u ∂μ‖ ≤
          ε / 4 :=
      (heqN Ψ hΨ_lip).trans hδL
    have havg_diff :
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Φ (QuotientGroup.mk (g (n : ℤ))) -
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Ψ (QuotientGroup.mk (g (n : ℤ)))‖ ≤ ε / 4 := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
              (Φ (QuotientGroup.mk (g (n : ℤ))) - Ψ (QuotientGroup.mk (g (n : ℤ))))‖
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              ‖Φ (QuotientGroup.mk (g (n : ℤ))) - Ψ (QuotientGroup.mk (g (n : ℤ)))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, (ε / 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hΦΨ _) (by positivity)
        _ = ε / 4 := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hN_pos), one_mul]
    rw [dist_eq_norm]
    let t₁ : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Φ (QuotientGroup.mk (g (n : ℤ))) -
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Ψ (QuotientGroup.mk (g (n : ℤ)))
    let t₂ : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Ψ (QuotientGroup.mk (g (n : ℤ))) -
      ∫ u, Ψ u ∂μ
    let t₃ : ℂ := ∫ u, Ψ u ∂μ - ∫ u, Φ u ∂μ
    have hsplit :
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Φ (QuotientGroup.mk (g (n : ℤ))) - ∫ u, Φ u ∂μ =
        t₁ + (t₂ + t₃) := by dsimp only [t₁, t₂, t₃]; ring
    rw [hsplit]
    have h1 : ‖t₁ + (t₂ + t₃)‖ ≤ ‖t₁‖ + ‖t₂ + t₃‖ := norm_add_le t₁ (t₂ + t₃)
    have h2 : ‖t₂ + t₃‖ ≤ ‖t₂‖ + ‖t₃‖ := norm_add_le t₂ t₃
    linarith

end QuotientGroup
