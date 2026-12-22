module

public import PaperLib.Analysis.QuantitativeRates.Basic

/-!
# Quantitative Metastability and Finite-Increment Descent Bounds

This module develops quantitative metastability notions (Tao 2008; Kohlenbach 2008, 2011;
Kohlenbach--Pinto 2022; Leu\c{s}tean--Pinto 2021) over
`PaperLib.Analysis.QuantitativeRates.Basic`:

- Rates of metastability (`IsRateOfMetastability`, `IsRateOfMetastabilityEps`) and rates of
  $L$-metastability (`IsRateOfLMetastability`), together with their mutual translations
  (`isRateOfMetastabilityEps_of_isRateOfMetastability`,
  `isRateOfMetastability_of_isRateOfMetastabilityEps`), equivalence with Cauchyness
  (`cauchySeq_of_isRateOfMetastability`, `isRateOfMetastability_of_isCauchyModulus`), and
  derivation of $L$-metastability from asymptotic regularity
  (`isRateOfLMetastability_of_isAsymptoticallyRegular`).
- Shifted and prefix-monotone metastability wrappers
  (`exists_mem_Icc_of_isRateOfMetastability_plus`,
  `exists_mem_Icc_of_isRateOfMetastability_maxPrefix`) used in quantitative fixed-point
  translations.
- Sequence-perturbation transfer (`isRateOfMetastability_of_dist_tendsto`) computing a rate of
  metastability of $(y_n)$ from a rate of metastability of $(x_n)$ and a rate of convergence to $0$
  of $d(x_n, y_n)$.
- Monotone bounded-potential metastability principles (`isRateOfMetastability_of_dist_sq_le_sub`
  and `isRateOfMetastability_of_dist_sq_le_sub_nonmonotone`) giving explicit $M^2 (k + 1)^2$
  and $4 M^2 (k + 1)^2$ metastability bounds for sequences controlled by monotone or vanishing
  parameter schedules.
- Concrete positive and sharpness witnesses (`isRateOfMetastability_const`,
  `not_isRateOfMetastability_alt_bool`).

## Main declarations

- `IsRateOfMetastability`, `IsRateOfMetastabilityEps`, `IsRateOfLMetastability`
- `cauchySeq_of_isRateOfMetastability`, `isRateOfMetastability_of_isCauchyModulus`
- `isRateOfMetastabilityEps_of_isRateOfMetastability`,
  `isRateOfMetastability_of_isRateOfMetastabilityEps`
- `exists_mem_Icc_of_isRateOfMetastability_plus`,
  `exists_mem_Icc_of_isRateOfMetastability_maxPrefix`
- `isRateOfMetastability_of_dist_tendsto`, `isRateOfLMetastability_of_isAsymptoticallyRegular`
- `isRateOfMetastability_of_dist_sq_le_sub`,
  `isRateOfMetastability_of_dist_sq_le_sub_nonmonotone`
- `isRateOfMetastability_const`, `not_isRateOfMetastability_alt_bool`

## References

* Paulo Firmino, Laurentiu Leustean, *Quantitative results on a generalized viscosity
  approximation method*, arXiv:2512.09968 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set

section MetastabilityDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping $\Omega : \mathbb{N} \times \mathbb{N}^{\mathbb{N}} \to \mathbb{N}$ is a *rate of
metastability* of $(x_n)_{n \in \mathbb{N}}$ if for every $k \in \mathbb{N}$ and
$g : \mathbb{N} \to \mathbb{N}$, there exists $N \le \Omega(k, g)$ such that
$d(x_i, x_j) \le (k + 1)^{-1}$ for all $i, j \in [N, N + g(N)]$. -/
def IsRateOfMetastability (x : ℕ → X) (Ω : ℕ → (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (k : ℕ) (g : ℕ → ℕ), ∃ N ≤ Ω k g,
    ∀ i ∈ Set.Icc N (N + g N), ∀ j ∈ Set.Icc N (N + g N), dist (x i) (x j) ≤ 1 / ((k : ℝ) + 1)

/-- Definitional equality for `IsRateOfMetastability`. -/
theorem isRateOfMetastability_def (x : ℕ → X) (Ω : ℕ → (ℕ → ℕ) → ℕ) :
    IsRateOfMetastability x Ω =
      (∀ (k : ℕ) (g : ℕ → ℕ), ∃ N ≤ Ω k g,
        ∀ i ∈ Set.Icc N (N + g N), ∀ j ∈ Set.Icc N (N + g N),
          dist (x i) (x j) ≤ 1 / ((k : ℝ) + 1)) :=
  rfl

/-- Characterization of `IsRateOfMetastability`. -/
@[simp, grind =]
theorem isRateOfMetastability_iff {x : ℕ → X} {Ω : ℕ → (ℕ → ℕ) → ℕ} :
    IsRateOfMetastability x Ω ↔
      ∀ (k : ℕ) (g : ℕ → ℕ), ∃ N ≤ Ω k g,
        ∀ i ∈ Set.Icc N (N + g N), ∀ j ∈ Set.Icc N (N + g N),
          dist (x i) (x j) ≤ 1 / ((k : ℝ) + 1) :=
  Iff.rfl

/-- A mapping $\Omega : \mathbb{R} \times \mathbb{N}^{\mathbb{N}} \to \mathbb{N}$ is a
*real-threshold rate of metastability* (in the sense of Kohlenbach--Pinto) if for every
$\varepsilon > 0$ and $g : \mathbb{N} \to \mathbb{N}$, there exists $N \le \Omega(\varepsilon, g)$
such that $d(x_i, x_j) \le \varepsilon$ for all $i, j \in [N, g(N)]$. -/
def IsRateOfMetastabilityEps (x : ℕ → X) (Ω : ℝ → (ℕ → ℕ) → ℕ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∀ (g : ℕ → ℕ), ∃ N ≤ Ω ε g,
    ∀ i ∈ Set.Icc N (g N), ∀ j ∈ Set.Icc N (g N), dist (x i) (x j) ≤ ε

/-- Definitional equality for `IsRateOfMetastabilityEps`. -/
theorem isRateOfMetastabilityEps_def (x : ℕ → X) (Ω : ℝ → (ℕ → ℕ) → ℕ) :
    IsRateOfMetastabilityEps x Ω =
      (∀ {ε : ℝ}, 0 < ε → ∀ (g : ℕ → ℕ), ∃ N ≤ Ω ε g,
        ∀ i ∈ Set.Icc N (g N), ∀ j ∈ Set.Icc N (g N), dist (x i) (x j) ≤ ε) :=
  rfl

/-- Characterization of `IsRateOfMetastabilityEps`. -/
@[simp, grind =]
theorem isRateOfMetastabilityEps_iff {x : ℕ → X} {Ω : ℝ → (ℕ → ℕ) → ℕ} :
    IsRateOfMetastabilityEps x Ω ↔
      ∀ {ε : ℝ}, 0 < ε → ∀ (g : ℕ → ℕ), ∃ N ≤ Ω ε g,
        ∀ i ∈ Set.Icc N (g N), ∀ j ∈ Set.Icc N (g N), dist (x i) (x j) ≤ ε :=
  Iff.rfl

/-- A mapping $\Phi_L : \mathbb{N} \to \mathbb{N}$ is a *rate of $L$-metastability*
($L \in \mathbb{N}^*$) if for every $k \in \mathbb{N}$ there exists $N \le \Phi_L(k)$ such that
$d(x_i, x_j) \le (k + 1)^{-1}$ for all $i, j \in [N, N + L]$. -/
def IsRateOfLMetastability (x : ℕ → X) (L : ℕ) (Φ : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ N ≤ Φ k,
    ∀ i ∈ Set.Icc N (N + L), ∀ j ∈ Set.Icc N (N + L), dist (x i) (x j) ≤ 1 / ((k : ℝ) + 1)

/-- Definitional equality for `IsRateOfLMetastability`. -/
theorem isRateOfLMetastability_def (x : ℕ → X) (L : ℕ) (Φ : ℕ → ℕ) :
    IsRateOfLMetastability x L Φ =
      (∀ k : ℕ, ∃ N ≤ Φ k,
        ∀ i ∈ Set.Icc N (N + L), ∀ j ∈ Set.Icc N (N + L),
          dist (x i) (x j) ≤ 1 / ((k : ℝ) + 1)) :=
  rfl

/-- Characterization of `IsRateOfLMetastability`. -/
@[simp, grind =]
theorem isRateOfLMetastability_iff {x : ℕ → X} {L : ℕ} {Φ : ℕ → ℕ} :
    IsRateOfLMetastability x L Φ ↔
      ∀ k : ℕ, ∃ N ≤ Φ k,
        ∀ i ∈ Set.Icc N (N + L), ∀ j ∈ Set.Icc N (N + L),
          dist (x i) (x j) ≤ 1 / ((k : ℝ) + 1) :=
  Iff.rfl

/-- Every sequence admitting a rate of metastability is Cauchy. -/
theorem cauchySeq_of_isRateOfMetastability {x : ℕ → X} {Ω : ℕ → (ℕ → ℕ) → ℕ}
    (hΩ : IsRateOfMetastability x Ω) : CauchySeq x := by
  classical
  rw [Metric.cauchySeq_iff]
  intro ε hε
  by_contra! hnot
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  choose i hi j hj hdist using hnot
  let g : ℕ → ℕ := fun N ↦ max (i N) (j N) - N
  obtain ⟨N, _, hN⟩ := hΩ k g
  have hi_mem : i N ∈ Set.Icc N (N + g N) := ⟨hi N, by dsimp [g]; omega⟩
  have hj_mem : j N ∈ Set.Icc N (N + g N) := ⟨hj N, by dsimp [g]; omega⟩
  linarith [hN (i N) hi_mem (j N) hj_mem, hdist N]

/-- Any Cauchy modulus $\varphi$ induces the constant-in-$g$ rate of metastability
$\Omega(k, g) = \varphi(k)$. -/
theorem isRateOfMetastability_of_isCauchyModulus {x : ℕ → X} {φ : ℕ → ℕ}
    (hφ : IsCauchyModulus x φ) : IsRateOfMetastability x (fun k _ ↦ φ k) := by
  intro k g
  refine ⟨φ k, le_rfl, fun i hi j hj ↦ ?_⟩
  rcases le_total i j with hij | hij
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [dist_comm]
    exact hφ k i p hi.1
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hφ k j p hj.1

/-- Translation from a rate of metastability $\Omega$ to the Kohlenbach--Pinto real-threshold
form $\Omega^*(\varepsilon, g) = \Omega(\lceil \varepsilon^{-1} \rceil - 1, g)$. -/
theorem isRateOfMetastabilityEps_of_isRateOfMetastability {x : ℕ → X} {Ω : ℕ → (ℕ → ℕ) → ℕ}
    (hΩ : IsRateOfMetastability x Ω) :
    IsRateOfMetastabilityEps x (fun ε g ↦ Ω (Nat.ceil ε⁻¹ - 1) g) := by
  intro ε hε g
  have hpos : 0 < ε⁻¹ := inv_pos.mpr hε
  have hceil_pos : 1 ≤ Nat.ceil ε⁻¹ := Nat.one_le_ceil_iff.mpr hpos
  obtain ⟨N, hNle, hN⟩ := hΩ (Nat.ceil ε⁻¹ - 1) g
  refine ⟨N, hNle, fun i hi j hj ↦ ?_⟩
  have hi' : i ∈ Set.Icc N (N + g N) := ⟨hi.1, hi.2.trans (Nat.le_add_left _ _)⟩
  have hj' : j ∈ Set.Icc N (N + g N) := ⟨hj.1, hj.2.trans (Nat.le_add_left _ _)⟩
  have hcast : ((Nat.ceil ε⁻¹ - 1 : ℕ) + 1 : ℝ) = (Nat.ceil ε⁻¹ : ℝ) := by
    norm_cast; omega
  have hle_ceil : ε⁻¹ ≤ (Nat.ceil ε⁻¹ : ℝ) := Nat.le_ceil ε⁻¹
  have hinv_le : 1 / ((Nat.ceil ε⁻¹ - 1 : ℕ) + 1 : ℝ) ≤ ε := by
    rw [hcast, one_div]
    exact inv_le_of_inv_le₀ hε hle_ceil
  exact (hN i hi' j hj').trans hinv_le

/-- Translation from a Kohlenbach--Pinto real-threshold rate $\Omega$ to a standard rate of
metastability $\tilde{\Omega}(k, g) = \Omega((k + 1)^{-1}, \tilde{g})$. -/
theorem isRateOfMetastability_of_isRateOfMetastabilityEps {x : ℕ → X} {Ω : ℝ → (ℕ → ℕ) → ℕ}
    (hΩ : IsRateOfMetastabilityEps x Ω) :
    IsRateOfMetastability x (fun k g ↦ Ω (1 / ((k : ℝ) + 1)) (funPlus g)) := by
  intro k g
  exact hΩ (by positivity : 0 < 1 / ((k : ℝ) + 1)) (funPlus g)

/-- Shifted metastability existence above a lower threshold `n : ℕ`:
$\Omega^+(k, g, n) = n + \Omega(k, g_n)$ with $g_n(m) = n + g(n + m)$. -/
theorem exists_mem_Icc_of_isRateOfMetastability_plus {x : ℕ → X} {Ω : ℕ → (ℕ → ℕ) → ℕ}
    (hΩ : IsRateOfMetastability x Ω) (k : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    ∃ N ∈ Set.Icc n (n + Ω k (fun m ↦ n + g (n + m))),
      ∀ i ∈ Set.Icc N (N + g N), ∀ j ∈ Set.Icc N (N + g N),
        dist (x i) (x j) ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨N', hN'le, hN'⟩ := hΩ k (fun m ↦ n + g (n + m))
  refine ⟨n + N', ⟨Nat.le_add_right n N', Nat.add_le_add_left hN'le n⟩, fun i hi j hj ↦ ?_⟩
  have hi' : i ∈ Set.Icc N' (N' + (n + g (n + N'))) :=
    ⟨Nat.le_trans (Nat.le_add_left N' n) hi.1, by linarith [hi.2]⟩
  have hj' : j ∈ Set.Icc N' (N' + (n + g (n + N'))) :=
    ⟨Nat.le_trans (Nat.le_add_left N' n) hj.1, by linarith [hj.2]⟩
  exact hN' i hi' j hj'

/-- Prefix-maximum metastability bound $\Omega^\dagger(k, g, n) = \max_{0 \le i \le n}
\Omega^+(k, g, i)$, which is monotone in `n`. -/
theorem exists_mem_Icc_of_isRateOfMetastability_maxPrefix {x : ℕ → X} {Ω : ℕ → (ℕ → ℕ) → ℕ}
    (hΩ : IsRateOfMetastability x Ω) (k : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    ∃ N ∈ Set.Icc n (maxPrefix (fun m ↦ m + Ω k (fun r ↦ m + g (m + r))) n),
      ∀ i ∈ Set.Icc N (N + g N), ∀ j ∈ Set.Icc N (N + g N),
        dist (x i) (x j) ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨N, hNmem, hN⟩ := exists_mem_Icc_of_isRateOfMetastability_plus hΩ k g n
  exact ⟨N, ⟨hNmem.1, hNmem.2.trans
    (self_le_maxPrefix (fun m ↦ m + Ω k (fun r ↦ m + g (m + r))) n)⟩, hN⟩

/-- Sequence-perturbation transfer for metastability: if $(x_n)$ has rate of metastability $\Omega$
and $d(x_n, y_n) \to 0$ with rate $\varphi$, then $(y_n)$ has rate of metastability
$\Gamma(k, g) = \max\{\varphi(3k + 2), \Omega(3k + 2, h_{k,g})\}$ with
$h_{k,g}(m) = \max\{\varphi(3k + 2), m\} - m + g(\max\{\varphi(3k + 2), m\})$. -/
theorem isRateOfMetastability_of_dist_tendsto {x y : ℕ → X} {Ω : ℕ → (ℕ → ℕ) → ℕ}
    {φ : ℕ → ℕ} (hΩ : IsRateOfMetastability x Ω)
    (hφ : IsRateOfConvergence (fun n ↦ dist (x n) (y n)) 0 φ) :
    IsRateOfMetastability y
      (fun k g ↦ max (φ (3 * k + 2))
        (Ω (3 * k + 2) (fun m ↦ max (φ (3 * k + 2)) m - m + g (max (φ (3 * k + 2)) m)))) := by
  intro k g
  set M₀ : ℕ := φ (3 * k + 2)
  set hkg : ℕ → ℕ := fun m ↦ max M₀ m - m + g (max M₀ m)
  obtain ⟨N', hN'le, hN'⟩ := hΩ (3 * k + 2) hkg
  refine ⟨max M₀ N', max_le_max le_rfl hN'le, fun i hi j hj ↦ ?_⟩
  have hmax_ge : N' ≤ max M₀ N' := le_max_right M₀ N'
  have hi' : i ∈ Set.Icc N' (N' + hkg N') :=
    ⟨hmax_ge.trans hi.1, hi.2.trans_eq (by dsimp [hkg]; omega)⟩
  have hj' : j ∈ Set.Icc N' (N' + hkg N') :=
    ⟨hmax_ge.trans hj.1, hj.2.trans_eq (by dsimp [hkg]; omega)⟩
  have hxi_yi : dist (x i) (y i) ≤ 1 / (3 * ((k : ℝ) + 1)) := by
    have h := hφ (3 * k + 2) i ((le_max_left M₀ N').trans hi.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
    exact h.trans_eq (by push_cast; ring)
  have hxj_yj : dist (x j) (y j) ≤ 1 / (3 * ((k : ℝ) + 1)) := by
    have h := hφ (3 * k + 2) j ((le_max_left M₀ N').trans hj.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
    exact h.trans_eq (by push_cast; ring)
  have hxij : dist (x i) (x j) ≤ 1 / (3 * ((k : ℝ) + 1)) := by
    have h := hN' i hi' j hj'
    exact h.trans_eq (by push_cast; ring)
  have htri1 := dist_triangle (y i) (x i) (x j)
  have htri2 := dist_triangle (y i) (x j) (y j)
  rw [dist_comm (y i) (x i)] at htri1
  have hsum : 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) := by
    field_simp; ring
  linarith

/-- Asymptotic regularity with rate $\varphi$ yields $L$-metastability with rate
$\varphi_L(k) = \varphi(L(k + 1) - 1)$ for every $L \ge 1$. -/
theorem isRateOfLMetastability_of_isAsymptoticallyRegular {x : ℕ → X} {φ : ℕ → ℕ}
    (hφ : IsRateOfAsymptoticRegularity x φ) {L : ℕ} (hL : 1 ≤ L) :
    IsRateOfLMetastability x L (fun k ↦ φ (L * (k + 1) - 1)) := by
  intro k
  refine ⟨φ (L * (k + 1) - 1), le_rfl, fun i hi j hj ↦ ?_⟩
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm]
    exact this j hj i hi (le_of_not_ge hij)
  have hLk_pos : 1 ≤ L * (k + 1) := Nat.mul_pos hL (Nat.succ_pos k)
  have hstep : ∀ l ∈ Finset.Ico i j,
      dist (x l) (x (l + 1)) ≤ 1 / ((L : ℝ) * ((k : ℝ) + 1)) := fun l hl ↦ by
    rw [Finset.mem_Ico] at hl
    have h := (isRateOfAsymptoticRegularity_iff.mp hφ) (L * (k + 1) - 1) l (hi.1.trans hl.1)
    have hcast : ((L * (k + 1) - 1 : ℕ) + 1 : ℝ) = (L : ℝ) * ((k : ℝ) + 1) := by
      have heq : L * (k + 1) - 1 + 1 = L * (k + 1) := Nat.sub_add_cancel hLk_pos
      norm_cast
    rwa [hcast] at h
  have htri : dist (x i) (x j) ≤ ∑ l ∈ Finset.Ico i j, dist (x l) (x (l + 1)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hico : Finset.Ico i (i + d + 1) = insert (i + d) (Finset.Ico i (i + d)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [← Nat.add_assoc, hico, Finset.sum_insert (by simp)]
      have htri' := dist_triangle (x i) (x (i + d)) (x (i + d + 1))
      have hi1 := hi.1
      have hj2 := hj.2
      have hmem_d : i + d ∈ Set.Icc (φ (L * (k + 1) - 1)) (φ (L * (k + 1) - 1) + L) :=
        ⟨by omega, by omega⟩
      have hstep_d : ∀ l ∈ Finset.Ico i (i + d),
          dist (x l) (x (l + 1)) ≤ 1 / ((L : ℝ) * ((k : ℝ) + 1)) :=
        fun l hl ↦ hstep l (Finset.Ico_subset_Ico_right (by omega) hl)
      linarith [ih hmem_d (by omega) hstep_d]
  have hcard : (Finset.Ico i j).card ≤ L := by
    rw [Nat.card_Ico]
    have hi1 := hi.1
    have hj2 := hj.2
    omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  calc dist (x i) (x j)
      ≤ ∑ l ∈ Finset.Ico i j, dist (x l) (x (l + 1)) := htri
    _ ≤ ∑ _l ∈ Finset.Ico i j, (1 / ((L : ℝ) * ((k : ℝ) + 1))) := Finset.sum_le_sum hstep
    _ = ((Finset.Ico i j).card : ℝ) * (1 / ((L : ℝ) * ((k : ℝ) + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * (1 / ((L : ℝ) * ((k : ℝ) + 1))) := by
        gcongr
    _ = 1 / ((k : ℝ) + 1) := by field_simp

end MetastabilityDefs

section PotentialMetastability

variable {X : Type*} [PseudoMetricSpace X]

/-- **Monotone Bounded-Potential Metastability Theorem**: if `f : ℕ → ℝ` is monotone, bounded
between `0` and `B`, and `dist (x i) (x j) ^ 2 ≤ f j - f i` for all `i ≤ j`, then
`Ω(k, g) = (funPlus g)^[M ^ 2 * (k + 1) ^ 2] 0` is a rate of metastability of `(x n)` whenever
`B ≤ (M : ℝ) ^ 2`. -/
theorem isRateOfMetastability_of_dist_sq_le_sub {x : ℕ → X} {f : ℕ → ℝ} {M : ℕ}
    (hf₀ : ∀ n, 0 ≤ f n) (hf_mono : Monotone f) (hf_bdd : ∀ n, f n ≤ (M : ℝ) ^ 2)
    (hdist : ∀ ⦃i j : ℕ⦄, i ≤ j → dist (x i) (x j) ^ 2 ≤ f j - f i) :
    IsRateOfMetastability x (fun k g ↦ (funPlus g)^[M ^ 2 * (k + 1) ^ 2] 0) := by
  intro k g
  set R : ℕ := M ^ 2 * (k + 1) ^ 2
  let n : ℕ → ℕ := fun r ↦ (funPlus g)^[r] 0
  have hn_mono : Monotone n := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp [n]
    | succ d ih =>
      calc n a ≤ n (a + d) := ih (Nat.le_add_right a d)
        _ ≤ n (a + (d + 1)) := by
            rw [← Nat.add_assoc]
            dsimp only [n]
            rw [Function.iterate_succ_apply']
            exact le_funPlus g ((funPlus g)^[a + d] 0)
  by_contra! hfail
  have hstep : ∀ r < R, 1 / ((k : ℝ) + 1) ^ 2 < f (n (r + 1)) - f (n r) := fun r hr ↦ by
    have hnr_le : n r ≤ n R := hn_mono hr.le
    obtain ⟨i, hi, j, hj, hgt⟩ := hfail (n r) hnr_le
    have hij : dist (x i) (x j) ^ 2 ≤ f (n (r + 1)) - f (n r) := by
      have hr1 : n (r + 1) = n r + g (n r) := by
        dsimp only [n]
        rw [Function.iterate_succ_apply', funPlus_apply]
      rw [hr1]
      wlog hij' : i ≤ j generalizing i j
      · rw [dist_comm]
        exact this j hj i hi (by rwa [dist_comm]) (le_of_not_ge hij')
      exact (hdist hij').trans (sub_le_sub (hf_mono hj.2) (hf_mono hi.1))
    have hsq_gt : 1 / ((k : ℝ) + 1) ^ 2 < dist (x i) (x j) ^ 2 := by
      have hgt' : ((k : ℝ) + 1)⁻¹ < dist (x i) (x j) := by simpa only [one_div] using hgt
      rw [one_div, ← inv_pow]
      nlinarith [show (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ by positivity]
    exact hsq_gt.trans_le hij
  have hsum_gt : (R : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) <
      ∑ r ∈ Finset.range R, (f (n (r + 1)) - f (n r)) := by
    by_cases hR0 : R = 0
    · exfalso
      obtain ⟨i, _, j, _, hgt⟩ := hfail 0 (Nat.zero_le _)
      have hk1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
      dsimp only [R] at hR0
      have hM0 : M = 0 := by nlinarith
      have hf0 : ∀ m, f m = 0 := fun m ↦ le_antisymm (by simpa [hM0] using hf_bdd m) (hf₀ m)
      have hd0 : dist (x i) (x j) = 0 := by
        have h := hdist (show min i j ≤ max i j from min_le_max)
        rw [hf0, hf0, sub_self] at h
        rcases le_total i j with hij | hij
        · rw [min_eq_left hij, max_eq_right hij] at h
          exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
        · rw [min_eq_right hij, max_eq_left hij, dist_comm] at h
          exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    · have hsum_const : (R : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) =
          ∑ _r ∈ Finset.range R, (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_const]
      exact Finset.sum_lt_sum (fun r hr ↦ (hstep r (Finset.mem_range.mp hr)).le)
        ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hR0), hstep 0 (Nat.pos_of_ne_zero hR0)⟩
  have htel : ∑ r ∈ Finset.range R, (f (n (r + 1)) - f (n r)) = f (n R) - f (n 0) :=
    Finset.sum_range_sub (fun r ↦ f (n r)) R
  have hMR : (R : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) = (M : ℝ) ^ 2 := by
    dsimp [R]; push_cast; field_simp
  linarith [hf_bdd (n R), hf₀ (n 0)]

/-- **Non-Monotone Schedule Potential Metastability Theorem** (Kohlenbach 2011):
suppose `σ : ℕ → ℕ` satisfies `∀ k n, σ k ≤ n → α n ≤ 1 / (k + 1)` and `h : ℕ → ℕ` satisfies
`∀ n, 1 / (h n + 1) ≤ α n` for `α : ℕ → ℝ` with `α n ∈ (0, 1]`. Suppose `z : ℝ → X` and
`φ : ℝ → ℝ` satisfy:
- `0 ≤ φ t ≤ M ^ 2` for all `t ∈ (0, 1]`,
- `t ≤ s → φ s ≤ φ t` on `(0, 1]`, and
- `s ≤ t → dist (z t) (z s) ^ 2 ≤ φ s - φ t` on `(0, 1]`.
Then `Ω(k, g) = maxPrefix σ (g_h^[4 * M ^ 2 * (k + 1) ^ 2] 0)` is a rate of metastability of
`n ↦ z (α n)`, where `g_h n = max_{0 ≤ i ≤ funPlus g (σ n)} h i`. -/
theorem isRateOfMetastability_of_dist_sq_le_sub_nonmonotone
    {z : ℝ → X} {φ : ℝ → ℝ} {α : ℕ → ℝ} {σ h : ℕ → ℕ} {M : ℕ}
    (hα_pos : ∀ n, 0 < α n) (hα_le : ∀ n, α n ≤ 1)
    (hσ : ∀ k n : ℕ, σ k ≤ n → α n ≤ 1 / ((k : ℝ) + 1))
    (hh : ∀ n : ℕ, 1 / ((h n : ℝ) + 1) ≤ α n)
    (hφ₀ : ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) 1 → 0 ≤ φ t)
    (hφ_anti : ∀ {s t : ℝ}, s ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Ioc (0 : ℝ) 1 → s ≤ t → φ t ≤ φ s)
    (hφ_bdd : ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) 1 → φ t ≤ (M : ℝ) ^ 2)
    (hdist : ∀ {s t : ℝ}, s ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Ioc (0 : ℝ) 1 →
      s ≤ t → dist (z t) (z s) ^ 2 ≤ φ s - φ t) :
    IsRateOfMetastability (fun n ↦ z (α n))
      (fun k g ↦ maxPrefix σ
        ((fun n ↦ (Finset.range (funPlus g (σ n) + 1)).sup h)^[4 * M ^ 2 * (k + 1) ^ 2] 0)) := by
  intro k g
  let gh : ℕ → ℕ := fun n ↦ (Finset.range (funPlus g (σ n) + 1)).sup h
  have hle_gh : ∀ n : ℕ, n ≤ gh n := fun n ↦ by
    have hα_mid := hσ n (σ n) le_rfl
    have hh_mid := hh (σ n)
    have hnh : n ≤ h (σ n) := by
      have h1 : 1 / ((h (σ n) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := hh_mid.trans hα_mid
      have h2 : (n : ℝ) + 1 ≤ (h (σ n) : ℝ) + 1 :=
        (one_div_le_one_div (by positivity) (by positivity)).mp h1
      exact_mod_cast (by linarith : (n : ℝ) ≤ (h (σ n) : ℝ))
    have hmem : σ n ∈ Finset.range (funPlus g (σ n) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_funPlus g (σ n)))
    exact hnh.trans (Finset.le_sup (f := h) hmem)
  let nr : ℕ → ℕ := fun r ↦ gh^[r] 0
  have hnr_mono : Monotone nr := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp [nr]
    | succ d ih =>
      calc nr a ≤ nr (a + d) := ih (Nat.le_add_right a d)
        _ ≤ nr (a + (d + 1)) := by
            rw [← Nat.add_assoc]
            dsimp only [nr]
            rw [Function.iterate_succ_apply']
            exact hle_gh (gh^[a + d] 0)
  set R₀ : ℕ := M ^ 2 * (k + 1) ^ 2
  set R : ℕ := 4 * M ^ 2 * (k + 1) ^ 2
  have hR₀_le : R₀ ≤ R := by dsimp [R₀, R]; nlinarith
  by_contra! hfail
  have hstep : ∀ r < R₀,
      1 / ((k : ℝ) + 1) ^ 2 <
        φ (1 / ((nr (r + 1) : ℝ) + 1)) - φ (1 / ((nr r : ℝ) + 1)) := fun r hr ↦ by
    set N := σ (nr r)
    have hN_le : N ≤ maxPrefix σ (nr R) :=
      le_maxPrefix σ (hnr_mono (hr.le.trans hR₀_le))
    obtain ⟨i, hi, j, hj, hgt⟩ := hfail N hN_le
    have hmem_inv (m : ℕ) : (1 / ((m : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
    have hmem_α (p : ℕ) : α p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hα_pos p, hα_le p⟩
    have hbounds {p : ℕ} (hp : p ∈ Set.Icc N (N + g N)) :
        1 / ((nr (r + 1) : ℝ) + 1) ≤ α p ∧ α p ≤ 1 / ((nr r : ℝ) + 1) := by
      refine ⟨?_, hσ (nr r) p hp.1⟩
      have hpmem : p ∈ Finset.range (funPlus g (σ (nr r)) + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)
      have hhp_le : h p ≤ nr (r + 1) := by
        dsimp only [nr]
        rw [Function.iterate_succ_apply']
        exact Finset.le_sup (f := h) hpmem
      have hinv : 1 / ((nr (r + 1) : ℝ) + 1) ≤ 1 / ((h p : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hhp_le 1)
      exact hinv.trans (hh p)
    obtain ⟨hi_lo, hi_hi⟩ := hbounds hi
    obtain ⟨hj_lo, hj_hi⟩ := hbounds hj
    have hdist_sq : dist (z (α i)) (z (α j)) ^ 2 ≤
        φ (1 / ((nr (r + 1) : ℝ) + 1)) - φ (1 / ((nr r : ℝ) + 1)) := by
      rcases le_total (α i) (α j) with hij | hij
      · have hd := hdist (hmem_α i) (hmem_α j) hij
        rw [dist_comm] at hd
        have h1 := hφ_anti (hmem_inv (nr (r + 1))) (hmem_α i) hi_lo
        have h2 := hφ_anti (hmem_α j) (hmem_inv (nr r)) hj_hi
        linarith
      · have hd := hdist (hmem_α j) (hmem_α i) hij
        have h1 := hφ_anti (hmem_inv (nr (r + 1))) (hmem_α j) hj_lo
        have h2 := hφ_anti (hmem_α i) (hmem_inv (nr r)) hi_hi
        linarith
    have hsq_gt : 1 / ((k : ℝ) + 1) ^ 2 < dist (z (α i)) (z (α j)) ^ 2 := by
      have hgt' : ((k : ℝ) + 1)⁻¹ < dist (z (α i)) (z (α j)) := by simpa only [one_div] using hgt
      rw [one_div, ← inv_pow]
      nlinarith [show (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ by positivity]
    exact hsq_gt.trans_le hdist_sq
  rcases eq_or_ne R₀ 0 with hR₀ | hR₀
  · obtain ⟨i, _, j, _, hgt⟩ := hfail (σ 0) (by
      have h0 : 0 ≤ nr R := Nat.zero_le _
      exact le_maxPrefix σ h0)
    have hk1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
    dsimp only [R₀] at hR₀
    have hM0 : M = 0 := by nlinarith
    have hmem_α (p : ℕ) : α p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hα_pos p, hα_le p⟩
    have hφ_zero (p : ℕ) : φ (α p) = 0 :=
      le_antisymm (by simpa [hM0] using hφ_bdd (hmem_α p)) (hφ₀ (hmem_α p))
    have hd0 : dist (z (α i)) (z (α j)) = 0 := by
      rcases le_total (α i) (α j) with hij | hij
      · have h := hdist (hmem_α i) (hmem_α j) hij
        rw [hφ_zero, hφ_zero, sub_self, dist_comm] at h
        exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
      · have h := hdist (hmem_α j) (hmem_α i) hij
        rw [hφ_zero, hφ_zero, sub_self] at h
        exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  · have hsum_gt : (R₀ : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) <
        ∑ r ∈ Finset.range R₀, (φ (1 / ((nr (r + 1) : ℝ) + 1)) - φ (1 / ((nr r : ℝ) + 1))) := by
      have hsum_const : (R₀ : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) =
          ∑ _r ∈ Finset.range R₀, (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_const]
      exact Finset.sum_lt_sum (fun r hr ↦ (hstep r (Finset.mem_range.mp hr)).le)
        ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hR₀), hstep 0 (Nat.pos_of_ne_zero hR₀)⟩
    have htel : ∑ r ∈ Finset.range R₀,
          (φ (1 / ((nr (r + 1) : ℝ) + 1)) - φ (1 / ((nr r : ℝ) + 1))) =
        φ (1 / ((nr R₀ : ℝ) + 1)) - φ (1 / ((nr 0 : ℝ) + 1)) :=
      Finset.sum_range_sub (fun r ↦ φ (1 / ((nr r : ℝ) + 1))) R₀
    have hmem_R₀ : (1 / ((nr R₀ : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (nr R₀)])
        (by positivity)⟩
    have hmem_0 : (1 / ((nr 0 : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (nr 0)])
        (by positivity)⟩
    have hMR : (R₀ : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) = (M : ℝ) ^ 2 := by
      dsimp [R₀]; push_cast; field_simp
    linarith [hφ_bdd hmem_R₀, hφ₀ hmem_0]

end PotentialMetastability

section Witnesses

/-- Positive witness: every constant sequence `(fun _ ↦ x₀)` in a pseudometric space admits
`fun _ _ ↦ 0` as a rate of metastability. -/
theorem isRateOfMetastability_const {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    IsRateOfMetastability (fun _ : ℕ ↦ x₀) (fun _ _ ↦ 0) := fun _ _ ↦
  ⟨0, le_rfl, fun _ _ _ _ ↦ by rw [dist_self]; positivity⟩

/-- Negative sharpness witness: the alternating sequence `n ↦ if Even n then (0 : ℝ) else 1`
admits no rate of metastability (just as it is not Cauchy). -/
theorem not_isRateOfMetastability_alt_bool :
    ¬ ∃ Ω : ℕ → (ℕ → ℕ) → ℕ,
      IsRateOfMetastability (fun n : ℕ ↦ if Even n then (0 : ℝ) else 1) Ω := by
  rintro ⟨Ω, hΩ⟩
  obtain ⟨N, _, hN⟩ := hΩ 1 (fun _ ↦ 1)
  have h := hN N ⟨le_rfl, by omega⟩ (N + 1) ⟨by omega, by omega⟩
  by_cases hNe : Even N
  · have hNo : ¬ Even (N + 1) := by simpa [Nat.even_add_one] using hNe
    simp [hNe, hNo, Real.dist_eq] at h
    norm_num at h
  · have hNo : Even (N + 1) := by simpa [Nat.even_add_one] using hNe
    simp [hNe, hNo, Real.dist_eq] at h
    norm_num at h

end Witnesses
