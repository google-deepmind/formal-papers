module

public import PaperLib.Topology.MetricSpace.QuasiIsometry

/-!
# Roughly Geodesic Spaces, Discrete Morse Stability, and Non-Elementary Hyperbolicity

This module develops roughly geodesic pseudometric spaces (`Metric.IsRoughlyGeodesicWith`,
`Metric.IsRoughlyGeodesic`), elementary embeddability into $\mathbb{R}$
(`Metric.IsElementarilyEmbeddable`), and non-elementary Gromov hyperbolicity
(`Metric.IsNonElementaryHyperbolic`). We prove dyadic chain Gromov-product bounds, discrete Morse
stability of quasi-geodesics in $\delta$-hyperbolic spaces, pullback of Gromov hyperbolicity along
quasi-isometric embeddings between roughly geodesic spaces, invariance of non-elementary
hyperbolicity under rough isometries and quasi-isometries, and `[Nontrivial]` positive and negative
witnesses on $\mathbb{R}$, $\mathbb{Z}$, $\{2^n : n \in \mathbb{N}\}$, and `Metric.ThreeRayStar`.

## Main declarations

- `Metric.IsRoughlyGeodesicWith`, `Metric.IsRoughlyGeodesic`,
  `Metric.isRoughlyGeodesicWith_one_real`, `Real.instIsRoughlyGeodesic`,
  `Metric.isRoughlyGeodesicWith_zero_int`, `Int.instIsRoughlyGeodesic`,
  `Metric.instNontrivialSubtypeTwoPow`, `Metric.not_isRoughlyGeodesic_subtype_two_pow`.
- `Metric.IsElementarilyEmbeddable`, `Metric.IsQuasiIsometricEmbedding.isElementarilyEmbeddable`,
  `Metric.IsQuasiIsometry.isElementarilyEmbeddable_iff`,
  `Metric.IsQuasiIsometric.isElementarilyEmbeddable_iff`, `Metric.isElementarilyEmbeddable_real`,
  `Metric.isElementarilyEmbeddable_int`, `Metric.IsNonElementaryHyperbolic`.
- `Metric.IsGromovHyperbolicWith.le_gromovProduct_of_chain`,
  `Metric.IsGromovHyperbolicWith.exists_morse_bound`,
  `Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic`,
  `Metric.IsQuasiIsometry.isGromovHyperbolic_iff`, `Metric.IsQuasiIsometric.isGromovHyperbolic_iff`,
  `Metric.IsQuasiIsometry.isNonElementaryHyperbolic_iff_of_one`,
  `Metric.IsQuasiIsometry.isNonElementaryHyperbolic_iff`,
  `Metric.IsQuasiIsometric.isNonElementaryHyperbolic_iff`.
- `Metric.not_isNonElementaryHyperbolic_int`, `Metric.ThreeRayStar`,
  `Metric.instMetricSpaceThreeRayStar`, `Metric.instNontrivialThreeRayStar`,
  `Metric.isRoughlyGeodesicWith_zero_threeRayStar`, `Metric.instIsRoughlyGeodesicThreeRayStar`,
  `Metric.isGromovHyperbolicWith_zero_threeRayStar`, `Metric.instIsGromovHyperbolicThreeRayStar`,
  `Metric.not_isElementarilyEmbeddable_threeRayStar`,
  `Metric.instIsNonElementaryHyperbolicThreeRayStar`.
-/

@[expose] public section

namespace Metric

private lemma exists_lt_of_zero_of_not {P : ℕ → Prop} (N : ℕ) (h0 : P 0) (hN : ¬ P N) :
    ∃ i < N, P i ∧ ¬ P (i + 1) := by
  by_contra! hall
  have hind : ∀ i ≤ N, P i := fun i ↦ by
    induction i with
    | zero => exact fun _ ↦ h0
    | succ i ih => exact fun hi ↦ hall i (Nat.lt_of_succ_le hi) (ih (Nat.le_of_succ_le hi))
  exact hN (hind N le_rfl)

private lemma le_mul_of_inv_mul_le {L x y : ℝ} (hL : 0 < L) (h : L⁻¹ * x ≤ y) : x ≤ L * y := by
  have hmul := mul_le_mul_of_nonneg_left h hL.le
  rwa [mul_inv_cancel_left₀ hL.ne'] at hmul

section RoughGeodesicAndElementary

/-- A pseudometric space $X$ is $c$-roughly geodesic ($c \in \mathbb{R}$) if $0 \le c$ and every
$x, y \in X$ can be joined by $\gamma : \{0, \dots, N\} \to X$ with $\gamma(0) = x$,
$\gamma(N) = y$, and $|(j - i) - \mathrm{dist}(\gamma(i), \gamma(j))| \le c$ for
$0 \le i \le j \le N$. -/
def IsRoughlyGeodesicWith (c : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ c ∧ ∀ x y : X, ∃ (N : ℕ) (γ : ℕ → X), γ 0 = x ∧ γ N = y ∧
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c

/-- Equational unfolding of `Metric.IsRoughlyGeodesicWith`. -/
theorem isRoughlyGeodesicWith_def (c : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsRoughlyGeodesicWith c X =
      (0 ≤ c ∧ ∀ x y : X, ∃ (N : ℕ) (γ : ℕ → X), γ 0 = x ∧ γ N = y ∧
        ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c) := rfl

/-- Logical characterization of `Metric.IsRoughlyGeodesicWith`. -/
@[grind =]
theorem isRoughlyGeodesicWith_iff {c : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsRoughlyGeodesicWith c X ↔
      0 ≤ c ∧ ∀ x y : X, ∃ (N : ℕ) (γ : ℕ → X), γ 0 = x ∧ γ N = y ∧
        ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c := Iff.rfl

/-- Nonnegativity $0 \le c$ of the roughness constant of a $c$-roughly geodesic space. -/
theorem IsRoughlyGeodesicWith.nonneg {c : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsRoughlyGeodesicWith c X) : 0 ≤ c := h.1

/-- Monotonicity of `Metric.IsRoughlyGeodesicWith` in the additive roughness constant $c$. -/
theorem IsRoughlyGeodesicWith.mono {c c' : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsRoughlyGeodesicWith c X) (hc : c ≤ c') : IsRoughlyGeodesicWith c' X :=
  ⟨h.1.trans hc, fun x y ↦
    let ⟨N, γ, h0, hN, hγ⟩ := h.2 x y
    ⟨N, γ, h0, hN, fun _ _ hij hjN ↦ (hγ hij hjN).trans hc⟩⟩

/-- Mixin class asserting that $X$ is $c$-roughly geodesic for some $c \in \mathbb{R}$. -/
class IsRoughlyGeodesic (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a rough-geodesicity constant $c \in \mathbb{R}$ for $X$. -/
  exists_isRoughlyGeodesicWith : ∃ c : ℝ, IsRoughlyGeodesicWith c X

/-- Logical characterization of `Metric.IsRoughlyGeodesic`. -/
@[grind =]
theorem isRoughlyGeodesic_iff {X : Type*} [PseudoMetricSpace X] :
    IsRoughlyGeodesic X ↔ ∃ c : ℝ, IsRoughlyGeodesicWith c X :=
  ⟨fun h ↦ h.exists_isRoughlyGeodesicWith, fun h ↦ ⟨h⟩⟩

/-- Every $c$-roughly geodesic pseudometric space is roughly geodesic. -/
theorem IsRoughlyGeodesicWith.isRoughlyGeodesic {c : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsRoughlyGeodesicWith c X) : IsRoughlyGeodesic X := ⟨⟨c, h⟩⟩

/-- The real line $\mathbb{R}$ with its standard Euclidean metric is $1$-roughly geodesic. -/
theorem isRoughlyGeodesicWith_one_real : IsRoughlyGeodesicWith 1 ℝ := by
  refine ⟨zero_le_one, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact ⟨0, fun _ ↦ x, rfl, rfl, fun i j _ hj0 ↦ by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      simp⟩
  · let d : ℝ := |y - x|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    let N : ℕ := ⌈d⌉₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hd_pos
    have hd_le : d ≤ (N : ℝ) := Nat.le_ceil d
    have hN_lt : (N : ℝ) < d + 1 := Nat.ceil_lt_add_one hd_pos.le
    refine ⟨N, fun i ↦ x + ((i : ℝ) / (N : ℝ)) * (y - x), by simp,
      by dsimp only; rw [div_self hN_pos.ne', one_mul, add_sub_cancel], fun i j hij hjN ↦ ?_⟩
    have hij_nn : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hij)
    have hij_le : (j : ℝ) - (i : ℝ) ≤ (N : ℝ) := by
      linarith [(Nat.cast_le (α := ℝ)).mpr hjN, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hdist : dist (x + ((i : ℝ) / (N : ℝ)) * (y - x))
        (x + ((j : ℝ) / (N : ℝ)) * (y - x)) = ((j : ℝ) - (i : ℝ)) / (N : ℝ) * d := by
      rw [Real.dist_eq, show (x + (i : ℝ) / (N : ℝ) * (y - x)) -
        (x + (j : ℝ) / (N : ℝ) * (y - x)) = -(((j : ℝ) - (i : ℝ)) / (N : ℝ) * (y - x)) by ring,
        abs_neg, abs_mul, abs_of_nonneg (div_nonneg hij_nn hN_pos.le)]
    rw [hdist, show (j : ℝ) - (i : ℝ) - ((j : ℝ) - (i : ℝ)) / (N : ℝ) * d =
      (((j : ℝ) - (i : ℝ)) / (N : ℝ)) * ((N : ℝ) - d) by field_simp [hN_pos.ne'],
      abs_of_nonneg (mul_nonneg (div_nonneg hij_nn hN_pos.le) (by linarith))]
    nlinarith [(div_le_one hN_pos).mpr hij_le]

end RoughGeodesicAndElementary

end Metric

namespace Real

/-- The real line $\mathbb{R}$ is roughly geodesic. -/
instance instIsRoughlyGeodesic : Metric.IsRoughlyGeodesic ℝ :=
  Metric.isRoughlyGeodesicWith_one_real.isRoughlyGeodesic

end Real

namespace Metric

section RoughGeodesicAndElementary

/-- The integer lattice $\mathbb{Z}$ with its standard metric is $0$-roughly geodesic. -/
theorem isRoughlyGeodesicWith_zero_int : IsRoughlyGeodesicWith 0 ℤ := by
  refine ⟨le_rfl, fun x y ↦ ?_⟩
  let N : ℕ := (y - x).natAbs
  let γ : ℕ → ℤ := fun i ↦ if x ≤ y then x + (i : ℤ) else x - (i : ℤ)
  refine ⟨N, γ, by simp [γ], ?_, fun i j hij _ ↦ ?_⟩
  · by_cases hle : x ≤ y <;> simp only [γ, hle, ↓reduceIte, N]
    · have := Int.natAbs_of_nonneg (sub_nonneg.mpr hle); omega
    · have : ((y - x).natAbs : ℤ) = x - y := by
        rw [← Int.natAbs_neg, neg_sub]
        exact Int.natAbs_of_nonneg (sub_nonneg.mpr (not_le.mp hle).le)
      omega
  · have hij_r : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hij)
    by_cases hle : x ≤ y <;> simp only [γ, hle, ↓reduceIte, Int.dist_eq] <;> push_cast
    · rw [show ((x : ℝ) + (i : ℝ)) - ((x : ℝ) + (j : ℝ)) = -((j : ℝ) - (i : ℝ)) by ring,
        abs_neg, abs_of_nonneg hij_r, sub_self, abs_zero]
    · rw [show ((x : ℝ) - (i : ℝ)) - ((x : ℝ) - (j : ℝ)) = (j : ℝ) - (i : ℝ) by ring,
        abs_of_nonneg hij_r, sub_self, abs_zero]

end RoughGeodesicAndElementary

end Metric

namespace Int

/-- The integer lattice $\mathbb{Z}$ is roughly geodesic. -/
instance instIsRoughlyGeodesic : Metric.IsRoughlyGeodesic ℤ :=
  Metric.isRoughlyGeodesicWith_zero_int.isRoughlyGeodesic

end Int

namespace Metric

section RoughGeodesicAndElementary

/-- The powers-of-two subspace $\{2^n : n \in \mathbb{N}\} \subseteq \mathbb{R}$ is nontrivial. -/
scoped instance instNontrivialSubtypeTwoPow : Nontrivial {x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n} :=
  ⟨⟨1, 0, by norm_num⟩, ⟨2, 1, by norm_num⟩, fun h ↦ by
    have := congrArg Subtype.val h; norm_num at this⟩

/-- Negative witness: $\{2^n : n \in \mathbb{N}\} \subseteq \mathbb{R}$ is not roughly geodesic. -/
theorem not_isRoughlyGeodesic_subtype_two_pow :
    ¬ IsRoughlyGeodesic {x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n} := by
  rintro ⟨c, hc, hgeo⟩
  let m : ℕ := ⌈c⌉₊ + 2
  have hm_gt : c + 1 < (2 : ℝ) ^ m := by
    have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self
    push_cast [m] at hpow; linarith [Nat.le_ceil c]
  obtain ⟨N, γ, hγ0, hγN, hγ⟩ := hgeo ⟨1, 0, by norm_num⟩ ⟨(2 : ℝ) ^ (m + 1), m + 1, rfl⟩
  have h0_le : (γ 0).val ≤ (2 : ℝ) ^ m := by rw [hγ0]; change (1 : ℝ) ≤ _; linarith
  have hN_gt : ¬ ((γ N).val ≤ (2 : ℝ) ^ m) := by
    rw [hγN]; change ¬ ((2 : ℝ) ^ (m + 1) ≤ _); rw [pow_succ]; linarith
  obtain ⟨i, hiN, hlo, hhi_not⟩ :=
    exists_lt_of_zero_of_not N (P := fun i ↦ (γ i).val ≤ (2 : ℝ) ^ m) h0_le hN_gt
  have hhi : (2 : ℝ) ^ m < (γ (i + 1)).val := not_le.mp hhi_not
  obtain ⟨k, hk⟩ := (γ (i + 1)).property
  have hmk : m + 1 ≤ k := by
    by_contra! hkm
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_succ_iff.mp hkm)]
  have hge_pow : 2 * (2 : ℝ) ^ m ≤ (γ (i + 1)).val := by
    rw [hk, show 2 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) by rw [pow_succ]; ring]
    exact pow_le_pow_right₀ (by norm_num) hmk
  have hstep := (abs_sub_le_iff.mp (hγ (Nat.le_add_right i 1) hiN)).2
  have hdist : (2 : ℝ) ^ m ≤ dist (γ i) (γ (i + 1)) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  push_cast at hstep; linarith

/-- A pseudometric space $X$ is elementarily embeddable if it admits an $(L, C)$-quasi-isometric
embedding into $\mathbb{R}$ for some $L, C \in \mathbb{R}$. -/
def IsElementarilyEmbeddable (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ (L C : ℝ) (f : X → ℝ), IsQuasiIsometricEmbedding L C f

/-- Equational unfolding of `Metric.IsElementarilyEmbeddable`. -/
theorem isElementarilyEmbeddable_def (X : Type*) [PseudoMetricSpace X] :
    IsElementarilyEmbeddable X = ∃ (L C : ℝ) (f : X → ℝ), IsQuasiIsometricEmbedding L C f := rfl

/-- Logical characterization of `Metric.IsElementarilyEmbeddable`. -/
@[grind =]
theorem isElementarilyEmbeddable_iff {X : Type*} [PseudoMetricSpace X] :
    IsElementarilyEmbeddable X ↔ ∃ (L C : ℝ) (f : X → ℝ), IsQuasiIsometricEmbedding L C f := Iff.rfl

section
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {f : X → Y}

/-- Elementary embeddability pulls back along any quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.isElementarilyEmbeddable (hf : IsQuasiIsometricEmbedding L C f)
    (hY : IsElementarilyEmbeddable Y) : IsElementarilyEmbeddable X :=
  let ⟨_, _, g, hg⟩ := hY; ⟨_, _, g ∘ f, hg.comp hf⟩

/-- Quasi-isometries preserve elementary embeddability in both directions. -/
theorem IsQuasiIsometry.isElementarilyEmbeddable_iff (hf : IsQuasiIsometry L C f) :
    IsElementarilyEmbeddable X ↔ IsElementarilyEmbeddable Y := by
  refine ⟨fun hX ↦ ?_, hf.isQuasiIsometricEmbedding.isElementarilyEmbeddable⟩
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact hg.isQuasiIsometricEmbedding.isElementarilyEmbeddable hX

/-- Quasi-isometric pseudometric spaces are simultaneously elementarily embeddable or not. -/
theorem IsQuasiIsometric.isElementarilyEmbeddable_iff (h : IsQuasiIsometric X Y) :
    IsElementarilyEmbeddable X ↔ IsElementarilyEmbeddable Y :=
  let ⟨_, _, _, hf⟩ := h; hf.isElementarilyEmbeddable_iff

end

/-- The real line $\mathbb{R}$ is elementarily embeddable via the identity map. -/
theorem isElementarilyEmbeddable_real : IsElementarilyEmbeddable ℝ :=
  ⟨1, 0, id, isometry_id.isQuasiIsometricEmbedding⟩

/-- The integer lattice $\mathbb{Z}$ is elementarily embeddable. -/
theorem isElementarilyEmbeddable_int : IsElementarilyEmbeddable ℤ :=
  isQuasiIsometry_intCast_real.isQuasiIsometricEmbedding.isElementarilyEmbeddable
    isElementarilyEmbeddable_real

/-- A pseudometric space $X$ is non-elementarily Gromov hyperbolic if it is Gromov hyperbolic and
does not admit any quasi-isometric embedding into $\mathbb{R}$. -/
class IsNonElementaryHyperbolic (X : Type*) [PseudoMetricSpace X] : Prop
    extends IsGromovHyperbolic X where
  /-- Non-existence of any quasi-isometric embedding of $X$ into $\mathbb{R}$. -/
  not_isElementarilyEmbeddable : ¬ IsElementarilyEmbeddable X

/-- Logical characterization of `Metric.IsNonElementaryHyperbolic`. -/
@[simp, grind =]
theorem isNonElementaryHyperbolic_iff {X : Type*} [PseudoMetricSpace X] :
    IsNonElementaryHyperbolic X ↔ IsGromovHyperbolic X ∧ ¬ IsElementarilyEmbeddable X :=
  ⟨fun h ↦ ⟨h.toIsGromovHyperbolic, h.not_isElementarilyEmbeddable⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsGromovHyperbolic := h₁, not_isElementarilyEmbeddable := h₂ }⟩

end RoughGeodesicAndElementary
section MorseAndHyperbolicityInvariance

/-- Dyadic chain Gromov-product bound: in a $\delta$-hyperbolic pseudometric space $Y$, for any
basepoint $w \in Y$ and any finite chain $z_0, \dots, z_m \in Y$ of length $1 \le m \le 2^k$ whose
consecutive Gromov products satisfy $M \le (z_i \mid z_{i+1})_w$ for all $0 \le i < m$, one has
$M - k \delta \le (z_0 \mid z_m)_w$. -/
theorem IsGromovHyperbolicWith.le_gromovProduct_of_chain {δ : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) (w : Y) (z : ℕ → Y) :
    ∀ {k m : ℕ}, 1 ≤ m → m ≤ 2 ^ k → ∀ {M : ℝ},
      (∀ i : ℕ, i < m → M ≤ gromovProduct w (z i) (z (i + 1))) →
      M - (k : ℝ) * δ ≤ gromovProduct w (z 0) (z m)
  | 0, m, hm1, hmk, _, hM => by
    obtain rfl : m = 1 := by omega
    simpa using hM 0 Nat.zero_lt_one
  | k + 1, m, hm1, hmk, M, hM => by
    by_cases hle : m ≤ 2 ^ k
    · have ih := hY.le_gromovProduct_of_chain w z hm1 hle hM
      push_cast; linarith [hY.nonneg]
    · let p : ℕ := 2 ^ k
      have hp_two : 2 ^ (k + 1) = p + p := by simp only [p, Nat.pow_succ]; omega
      have hmp_le : m - p ≤ 2 ^ k := by omega
      have ih₁ := hY.le_gromovProduct_of_chain w z Nat.one_le_two_pow (le_refl (2 ^ k))
        (fun i hi ↦ hM i (hi.trans_le (Nat.le_of_not_ge hle)))
      have ih₂ := hY.le_gromovProduct_of_chain w (fun i ↦ z (p + i)) (by omega) hmp_le
        (fun i hi ↦ by simpa only [Nat.add_assoc] using hM (p + i) (by omega))
      rw [Nat.add_zero, show p + (m - p) = m by omega] at ih₂
      have hgp := hY.le_gromovProduct w (z 0) (z p) (z m)
      have hmin := le_min ih₁ ih₂
      push_cast; linarith

private lemma exists_pow_two_sandwich : ∀ {m : ℕ}, 1 ≤ m → ∃ k : ℕ, m ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * m
  | 0, hm => by omega
  | 1, _ => ⟨0, le_rfl, by omega⟩
  | m + 2, _ => by
    obtain ⟨k, hk₁, hk₂⟩ := exists_pow_two_sandwich (m := m + 1) (by omega)
    by_cases hle : m + 2 ≤ 2 ^ k
    · exact ⟨k, hle, by omega⟩
    · have heq : 2 ^ k = m + 1 := by omega
      exact ⟨k + 1, by rw [Nat.pow_succ, heq]; omega, by rw [Nat.pow_succ, heq]; omega⟩

private lemma nat_cast_sq_le_four_mul_two_pow : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k
  | 0 | 1 | 2 | 3 => by norm_num
  | k + 4 =>
    calc ((k + 4 : ℕ) : ℝ) ^ 2
      _ ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ ≤ 2 * (4 * (2 : ℝ) ^ (k + 3)) := by linarith [nat_cast_sq_le_four_mul_two_pow (k + 3)]
      _ = 4 * (2 : ℝ) ^ (k + 4) := by rw [pow_succ]; ring

/-- Discrete Morse stability of quasi-geodesics in a Gromov $\delta$-hyperbolic pseudometric space:
given $\delta \ge 0$, $c \ge 0$, $L \ge 1$, and $C \ge 0$, there exists $H \ge 0$ such that for
every discrete $c$-rough geodesic $\alpha : \{0, \dots, N\} \to Y$ and every discrete
$(L, C)$-quasi-geodesic $\beta : \{0, \dots, M\} \to Y$ with $\alpha(0) = \beta(0)$ and
$\alpha(N) = \beta(M)$, every $\alpha(t)$ ($t \le N$) lies within distance $H$ of
$\{\beta(0), \dots, \beta(M)\}$. -/
theorem IsGromovHyperbolicWith.exists_morse_bound {δ : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) {c L C : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (N M : ℕ) (α β : ℕ → Y),
      α 0 = β 0 → α N = β M →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (α i) (α j)| ≤ c) →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ M →
        L⁻¹ * ((j : ℝ) - (i : ℝ)) - C ≤ dist (β i) (β j) ∧
          dist (β i) (β j) ≤ L * ((j : ℝ) - (i : ℝ)) + C) →
      ∀ t : ℕ, t ≤ N → ∃ s : ℕ, s ≤ M ∧ dist (α t) (β s) ≤ H := by
  have hδ : 0 ≤ δ := hY.nonneg
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  let A₀ : ℝ := (3 / 2) * c + (1 / 2) * (L + C) + 2 * δ
  have hA₀ : A₀ = (3 / 2) * c + (1 / 2) * (L + C) + 2 * δ := rfl
  let P : ℝ := 2 * L * (6 * A₀ + 3 * c + C + 2)
  let Q : ℝ := 12 * L * δ
  let H : ℝ := max 1 (A₀ + (4 * P + 4 * Q + 1) * δ)
  obtain ⟨hP, hQ⟩ : 0 ≤ P ∧ 0 ≤ Q := ⟨by positivity, by positivity⟩
  refine ⟨H, le_max_of_le_left zero_le_one, fun N M α β h0 hNM hα hβ t ht ↦ ?_⟩
  have hM_ne : (Finset.range (M + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  have hN_ne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let dβ : ℕ → ℝ := fun u ↦ (Finset.range (M + 1)).inf' hM_ne (fun s ↦ dist (α u) (β s))
  have hdβ_le : ∀ u s, s ≤ M → dβ u ≤ dist (α u) (β s) := fun u s hs ↦
    Finset.inf'_le _ (Finset.mem_range.mpr (show s < M + 1 by omega))
  have hdβ_att : ∀ u, ∃ s ≤ M, dist (α u) (β s) = dβ u := fun u ↦ by
    obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_inf' hM_ne (fun s ↦ dist (α u) (β s))
    exact ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), hseq.symm⟩
  let D : ℝ := (Finset.range (N + 1)).sup' hN_ne dβ
  have hdβ_le_D : ∀ u ≤ N, dβ u ≤ D := fun u hu ↦
    Finset.le_sup' dβ (Finset.mem_range.mpr (show u < N + 1 by omega))
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup' hN_ne dβ
  have ht₀N : t₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_mem)
  obtain ⟨s_t, hstM, hst_eq⟩ := hdβ_att t
  suffices hDH : D ≤ H from ⟨s_t, hstM, (hst_eq.le.trans (hdβ_le_D t ht)).trans hDH⟩
  by_cases hD1 : D ≤ max 1 A₀
  · exact hD1.trans (max_le (le_max_left _ _) (le_max_of_le_right (by nlinarith)))
  push Not at hD1
  have hD_pos : 0 < D := zero_lt_one.trans (max_lt_iff.mp hD1).1
  have hD_gt_A₀ : A₀ < D := (max_lt_iff.mp hD1).2
  have hw_le : ∀ s ≤ M, D ≤ dist (α t₀) (β s) := fun s hs ↦ ht₀_eq.trans_le (hdβ_le t₀ s hs)
  let r : ℕ := ⌈2 * D + c⌉₊
  have hr_lo : 2 * D + c ≤ (r : ℝ) := Nat.le_ceil _
  have hr_hi : (r : ℝ) < 2 * D + c + 1 := Nat.ceil_lt_add_one (by positivity)
  let t₁ : ℕ := t₀ - r; let t₂ : ℕ := min N (t₀ + r)
  have ht₁_le : t₁ ≤ t₀ := Nat.sub_le t₀ r
  have ht₀_le₂ : t₀ ≤ t₂ := le_min ht₀N (Nat.le_add_right t₀ r)
  have ht₂N : t₂ ≤ N := min_le_left N (t₀ + r)
  have hgp_α : gromovProduct (α t₀) (α t₁) (α t₂) ≤ (3 / 2) * c := by
    linarith [(abs_sub_le_iff.mp (hα ht₁_le ht₀N)).2, (abs_sub_le_iff.mp (hα ht₀_le₂ ht₂N)).2,
      (abs_sub_le_iff.mp (hα (ht₁_le.trans ht₀_le₂) ht₂N)).1,
      gromovProduct_eq (α t₀) (α t₁) (α t₂), dist_comm (α t₀) (α t₁)]
  have hs₁_ex : ∃ s₁ ≤ M, dist (α t₁) (β s₁) ≤ D ∧ D ≤ gromovProduct (α t₀) (α t₁) (β s₁) := by
    by_cases ht₁0 : t₁ = 0
    · refine ⟨0, Nat.zero_le M, by rw [ht₁0, h0, dist_self]; exact hD_pos.le, ?_⟩
      rw [ht₁0, h0, gromovProduct_self]; exact hw_le 0 (Nat.zero_le M)
    · obtain ⟨s₁, hs₁M, hs₁_eq⟩ := hdβ_att t₁
      have hs₁D := hs₁_eq.le.trans (hdβ_le_D t₁ (ht₁_le.trans ht₀N))
      have hr_t₀ : r ≤ t₀ := by simp only [t₁] at ht₁0; omega
      have hsub : (t₀ : ℝ) - (t₁ : ℝ) = (r : ℝ) := by simp only [t₁]; rw [Nat.cast_sub hr_t₀]; ring
      have hd_wt₁ : 2 * D ≤ dist (α t₀) (α t₁) := by
        linarith [(abs_sub_le_iff.mp (hα ht₁_le ht₀N)).1, dist_comm (α t₀) (α t₁)]
      exact ⟨s₁, hs₁M, hs₁D, by linarith [gromovProduct_eq (α t₀) (α t₁) (β s₁), hw_le s₁ hs₁M]⟩
  have hs₂_ex : ∃ s₂ ≤ M, dist (α t₂) (β s₂) ≤ D ∧ D ≤ gromovProduct (α t₀) (α t₂) (β s₂) := by
    by_cases ht₂eq : t₂ = N
    · refine ⟨M, le_rfl, by rw [ht₂eq, hNM, dist_self]; exact hD_pos.le, ?_⟩
      rw [ht₂eq, hNM, gromovProduct_self]; exact hw_le M le_rfl
    · obtain ⟨s₂, hs₂M, hs₂_eq⟩ := hdβ_att t₂
      have hs₂D := hs₂_eq.le.trans (hdβ_le_D t₂ ht₂N)
      have ht₂_val : t₂ = t₀ + r := by simp only [t₂] at ht₂eq ⊢; omega
      have hsub : (t₂ : ℝ) - (t₀ : ℝ) = (r : ℝ) := by rw [ht₂_val]; push_cast; ring
      have hd_wt₂ : 2 * D ≤ dist (α t₀) (α t₂) := by
        linarith [(abs_sub_le_iff.mp (hα ht₀_le₂ ht₂N)).1]
      exact ⟨s₂, hs₂M, hs₂D, by linarith [gromovProduct_eq (α t₀) (α t₂) (β s₂), hw_le s₂ hs₂M]⟩
  obtain ⟨s₁, hs₁M, hd_s₁, hgp_s₁⟩ := hs₁_ex
  obtain ⟨s₂, hs₂M, hd_s₂, hgp_s₂⟩ := hs₂_ex
  have hgp_β : gromovProduct (α t₀) (β s₁) (β s₂) ≤ (3 / 2) * c + 2 * δ := by
    have hstep1 := hY.le_gromovProduct (α t₀) (α t₁) (β s₁) (α t₂)
    have hstep2 := hY.le_gromovProduct (α t₀) (β s₁) (β s₂) (α t₂)
    rw [gromovProduct_comm (α t₀) (β s₂) (α t₂)] at hstep2
    have h_mid : gromovProduct (α t₀) (β s₁) (α t₂) ≤ (3 / 2) * c + δ := by
      rw [sub_le_iff_le_add, min_le_iff] at hstep1; rcases hstep1 with h1 | h2 <;> linarith
    rw [sub_le_iff_le_add, min_le_iff] at hstep2; rcases hstep2 with h1 | h2 <;> linarith
  let a : ℕ := min s₁ s₂; let b : ℕ := max s₁ s₂
  have hab_le : a ≤ b := min_le_max; have hbM : b ≤ M := max_le hs₁M hs₂M
  have hgp_ab : gromovProduct (α t₀) (β a) (β b) ≤ (3 / 2) * c + 2 * δ := by
    rcases le_total s₁ s₂ with hle | hle
    · simpa [a, b, min_eq_left hle, max_eq_right hle] using hgp_β
    · simpa [a, b, min_eq_right hle, max_eq_left hle, gromovProduct_comm] using hgp_β
  have hab_lt : a < b := by
    by_contra h_not_lt
    have heq : a = b := by omega
    rw [← heq, gromovProduct_self] at hgp_ab
    linarith [hw_le a (hab_le.trans hbM)]
  let m : ℕ := b - a
  have hm1 : 1 ≤ m := by omega
  have hm_bound : (m : ℝ) ≤ L * (6 * D + 3 * c + C + 2) := by
    have ht₂t₁_le : (t₂ : ℝ) - (t₁ : ℝ) ≤ 2 * (r : ℝ) := by
      have h1 : (t₂ : ℝ) ≤ (t₀ : ℝ) + (r : ℝ) := by exact_mod_cast min_le_right N (t₀ + r)
      have h2 : (t₀ : ℝ) - (r : ℝ) ≤ (t₁ : ℝ) := by
        by_cases h : r ≤ t₀
        · exact (Nat.cast_sub h).ge
        · have : (t₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (not_le.mp h).le
          linarith [(Nat.cast_nonneg t₁ : (0 : ℝ) ≤ t₁)]
      linarith
    have hd_ab : dist (β a) (β b) ≤ 6 * D + 3 * c + 2 := by
      have hd_eq : dist (β a) (β b) = dist (β s₁) (β s₂) := by
        rcases le_total s₁ s₂ with hle | hle
        · simp [a, b, min_eq_left hle, max_eq_right hle]
        · simp [a, b, min_eq_right hle, max_eq_left hle, dist_comm]
      rw [hd_eq]
      linarith [dist_triangle4 (β s₁) (α t₁) (α t₂) (β s₂), dist_comm (β s₁) (α t₁),
        (abs_sub_le_iff.mp (hα (ht₁_le.trans ht₀_le₂) ht₂N)).2]
    have hβ_lo := (hβ hab_le hbM).1
    rw [← Nat.cast_sub hab_le] at hβ_lo
    exact le_mul_of_inv_mul_le hL_pos (by linarith)
  obtain ⟨k, hmk, hk2m⟩ := exists_pow_two_sandwich hm1
  have hchain := hY.le_gromovProduct_of_chain (α t₀) (fun i ↦ β (a + i)) hm1 hmk
    (M := D - (1 / 2) * (L + C)) fun i hi ↦ by
      rw [← Nat.add_assoc]
      have hiM : a + i + 1 ≤ M := by omega
      have h := (hβ (Nat.le_succ (a + i)) hiM).2; push_cast at h
      linarith [hw_le (a + i) (by omega), hw_le (a + i + 1) hiM,
        gromovProduct_eq (α t₀) (β (a + i)) (β (a + i + 1))]
  rw [Nat.add_zero, show a + m = b by omega] at hchain
  have hD_k : D ≤ A₀ + (k : ℝ) * δ := by linarith
  have hpow_k : (2 : ℝ) ^ k ≤ P + Q * (k : ℝ) := by
    have hk_real : (2 : ℝ) ^ k ≤ 2 * (m : ℝ) := by exact_mod_cast hk2m
    have h2m : 2 * (m : ℝ) ≤ 2 * L * (6 * (A₀ + (k : ℝ) * δ) + 3 * c + C + 2) := by nlinarith
    linarith [show 2 * L * (6 * (A₀ + (k : ℝ) * δ) + 3 * c + C + 2) = P + Q * (k : ℝ) by ring]
  have hk_le : (k : ℝ) ≤ 4 * P + 4 * Q + 1 := by
    have hk_sq : (k : ℝ) ^ 2 ≤ 4 * P + 4 * Q * (k : ℝ) := by
      linarith [nat_cast_sq_le_four_mul_two_pow k]
    by_contra! hgt
    nlinarith [show 1 ≤ (k : ℝ) by linarith, show 4 * P + 1 ≤ (k : ℝ) - 4 * Q by linarith]
  exact (hD_k.trans (add_le_add_right (mul_le_mul_of_nonneg_right hk_le hδ) A₀)).trans
    (le_max_right _ _)

private lemma exists_hausdorff_morse_bound {δ : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) {c L C : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (hC : 0 ≤ C) :
    ∃ H' : ℝ, 0 ≤ H' ∧ ∀ (N M : ℕ) (α β : ℕ → Y),
      α 0 = β 0 → α N = β M →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (α i) (α j)| ≤ c) →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ M →
        L⁻¹ * ((j : ℝ) - (i : ℝ)) - C ≤ dist (β i) (β j) ∧
          dist (β i) (β j) ≤ L * ((j : ℝ) - (i : ℝ)) + C) →
      (∀ t ≤ N, ∃ s ≤ M, dist (α t) (β s) ≤ H') ∧
        (∀ s ≤ M, ∃ t ≤ N, dist (β s) (α t) ≤ H') := by
  obtain ⟨H, hH, hmorse⟩ := hY.exists_morse_bound hc hL hC
  let J : ℝ := L * (2 * H + c + C + 1); let H' : ℝ := H + L * J + C
  have hJ : 0 ≤ J := by positivity
  have hH' : 0 ≤ H' := by positivity
  refine ⟨H', hH', fun N M α β h0 hNM hα hβ ↦
    ⟨fun t ht ↦ let ⟨s, hs, hd⟩ := hmorse N M α β h0 hNM hα hβ t ht
      ⟨s, hs, hd.trans (by nlinarith)⟩,
      fun s hs ↦ ?_⟩⟩
  classical
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  by_cases hN0 : N = 0
  · refine ⟨0, Nat.zero_le N, ?_⟩
    have hlo := (hβ (Nat.zero_le M) le_rfl).1
    rw [← hNM, hN0, h0, dist_self, Nat.cast_zero, sub_zero] at hlo
    have hM_le : (M : ℝ) ≤ L * C := le_mul_of_inv_mul_le hL_pos (by linarith)
    have hs_le : (s : ℝ) ≤ J :=
      (Nat.cast_le.mpr hs).trans (hM_le.trans (by simp only [J]; nlinarith))
    have hd_β : dist (β 0) (β s) ≤ L * (s : ℝ) + C := by simpa using (hβ (Nat.zero_le s) hs).2
    rw [h0, dist_comm]; nlinarith
  · let φ : ℕ → ℕ := fun u ↦
      if u = 0 then 0 else if u = N then M else
        if hu : u ≤ N then Classical.choose (hmorse N M α β h0 hNM hα hβ u hu) else 0
    have hφM : ∀ u ≤ N, φ u ≤ M := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [φ, hu0]
      · by_cases huN : u = N
        · subst huN; simp [φ, hN0]
        · simp only [φ, hu0, huN, ↓reduceIte, hu, ↓reduceDIte]
          exact (Classical.choose_spec (hmorse N M α β h0 hNM hα hβ u hu)).1
    have hφ_dist : ∀ u ≤ N, dist (α u) (β (φ u)) ≤ H := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [φ, hu0, h0, hH]
      · by_cases huN : u = N
        · subst huN; simp [φ, hN0, hNM, hH]
        · simp only [φ, hu0, huN, ↓reduceIte, hu, ↓reduceDIte]
          exact (Classical.choose_spec (hmorse N M α β h0 hNM hα hβ u hu)).2
    by_cases hsM : s = M
    · exact ⟨N, le_rfl, by rw [hsM, ← hNM, dist_self]; exact hH'⟩
    · obtain ⟨u, huN, hlo_u, hhi_not⟩ := exists_lt_of_zero_of_not N (P := fun u ↦ φ u ≤ s)
        (by simp [φ]) (by simp only [φ, hN0, ↓reduceIte]; omega)
      have hhi_u : s < φ (u + 1) := not_le.mp hhi_not
      have hjump : ((φ (u + 1) : ℝ) - (φ u : ℝ)) ≤ J := by
        have hd_α : dist (α u) (α (u + 1)) ≤ 1 + c := by
          have h := (abs_sub_le_iff.mp (hα (Nat.le_succ u) huN)).2; push_cast at h; linarith
        have hd_β : dist (β (φ u)) (β (φ (u + 1))) ≤ 2 * H + c + 1 := by
          linarith [dist_triangle4 (β (φ u)) (α u) (α (u + 1)) (β (φ (u + 1))),
            hφ_dist u huN.le, hφ_dist (u + 1) huN, dist_comm (β (φ u)) (α u)]
        exact le_mul_of_inv_mul_le hL_pos
          (by linarith [(hβ (hlo_u.trans hhi_u.le) (hφM (u + 1) huN)).1])
      refine ⟨u, huN.le, ?_⟩
      have hs_diff : (s : ℝ) - (φ u : ℝ) ≤ J := by
        linarith [(Nat.cast_le (α := ℝ)).mpr hhi_u.le]
      have hd1 : dist (β s) (β (φ u)) ≤ L * J + C := by
        rw [dist_comm]; nlinarith [(hβ hlo_u hs).2]
      linarith [dist_triangle (β s) (β (φ u)) (α u), hφ_dist u huN.le,
        dist_comm (α u) (β (φ u))]

private lemma rough_geodesic_zero {c : ℝ} {X : Type*} [PseudoMetricSpace X] {N t : ℕ} {a : X}
    {γ : ℕ → X} (h0 : γ 0 = a) (ht : t ≤ N)
    (hγ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c) :
    (t : ℝ) - c ≤ dist a (γ t) ∧ dist a (γ t) ≤ (t : ℝ) + c := by
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hγ (Nat.zero_le t) ht)
  rw [h0, Nat.cast_zero, sub_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma rough_triangle_slim_half {δ c : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) (hc : 0 ≤ c) {a b e : Y} {Nab Nae : ℕ}
    {γab γae : ℕ → Y} (hab0 : γab 0 = a) (habN : γab Nab = b)
    (hae0 : γae 0 = a) (haeN : γae Nae = e)
    (hγab : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab → |(j : ℝ) - (i : ℝ) - dist (γab i) (γab j)| ≤ c)
    (hγae : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nae → |(j : ℝ) - (i : ℝ) - dist (γae i) (γae j)| ≤ c)
    {t : ℕ} (ht : t ≤ Nae) (ht_gp : (t : ℝ) ≤ gromovProduct a b e + c) :
    ∃ s ≤ Nab, dist (γae t) (γab s) ≤ 4 * δ + 9 * c := by
  let s : ℕ := min t Nab
  have hs_le : s ≤ Nab := min_le_right t Nab
  have hdab := rough_geodesic_zero hab0 le_rfl hγab
  have hdae := rough_geodesic_zero hae0 le_rfl hγae
  have hdau := rough_geodesic_zero hae0 ht hγae
  have hdav := rough_geodesic_zero hab0 hs_le hγab
  rw [habN] at hdab; rw [haeN] at hdae
  have hs_lo : (t : ℝ) - 2 * c ≤ (s : ℝ) := by
    rcases le_total t Nab with hle | hle
    · rw [show s = t from min_eq_left hle]; linarith
    · rw [show s = Nab from min_eq_right hle]; linarith [gromovProduct_le_dist_left a b e]
  have hs_hi : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast min_le_left t Nab
  have hgp_aue : (t : ℝ) - (3 / 2) * c ≤ gromovProduct a (γae t) e := by
    have h3 := (abs_sub_le_iff.mp (hγae ht le_rfl)).2
    rw [haeN] at h3; linarith [gromovProduct_eq a (γae t) e]
  have hgp_avb : (t : ℝ) - (7 / 2) * c ≤ gromovProduct a (γab s) b := by
    have h3 := (abs_sub_le_iff.mp (hγab hs_le le_rfl)).2
    rw [habN] at h3; linarith [gromovProduct_eq a (γab s) b]
  have hgp_ave : (t : ℝ) - (7 / 2) * c - δ ≤ gromovProduct a (γab s) e := by
    linarith [hY.le_gromovProduct a (γab s) b e,
      le_min hgp_avb (show (t : ℝ) - (7 / 2) * c ≤ gromovProduct a b e by linarith)]
  have hgp_avu : (t : ℝ) - (7 / 2) * c - 2 * δ ≤ gromovProduct a (γab s) (γae t) := by
    have h := hY.le_gromovProduct a (γab s) e (γae t); rw [gromovProduct_comm a e (γae t)] at h
    linarith [le_min hgp_ave (show (t : ℝ) - (7 / 2) * c - δ ≤ gromovProduct a (γae t) e by
      linarith [hY.nonneg])]
  exact ⟨s, hs_le, by linarith [gromovProduct_eq a (γab s) (γae t), dist_comm (γab s) (γae t)]⟩

private lemma rough_geodesic_rev {c : ℝ} {X : Type*} [PseudoMetricSpace X] {N : ℕ} {γ : ℕ → X}
    (hγ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N →
      |(j : ℝ) - (i : ℝ) - dist (γ (N - i)) (γ (N - j))| ≤ c := fun i j hij hjN ↦ by
  have hsub : ((N - i : ℕ) : ℝ) - ((N - j : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub (hij.trans hjN), Nat.cast_sub hjN]; ring
  rw [dist_comm (γ (N - i)), ← hsub]
  exact hγ (Nat.sub_le_sub_left hij N) (Nat.sub_le N i)

private lemma rough_triangle_slim {δ c : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) (hc : 0 ≤ c) {a b e : Y} {Nab Nbe Nae : ℕ}
    {γab γbe γae : ℕ → Y} (hab0 : γab 0 = a) (habN : γab Nab = b)
    (hbe0 : γbe 0 = b) (hbeN : γbe Nbe = e) (hae0 : γae 0 = a) (haeN : γae Nae = e)
    (hγab : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab → |(j : ℝ) - (i : ℝ) - dist (γab i) (γab j)| ≤ c)
    (hγbe : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nbe → |(j : ℝ) - (i : ℝ) - dist (γbe i) (γbe j)| ≤ c)
    (hγae : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nae → |(j : ℝ) - (i : ℝ) - dist (γae i) (γae j)| ≤ c)
    {t : ℕ} (ht : t ≤ Nae) :
    (∃ s ≤ Nab, dist (γae t) (γab s) ≤ 4 * δ + 9 * c) ∨
      (∃ s ≤ Nbe, dist (γae t) (γbe s) ≤ 4 * δ + 9 * c) := by
  by_cases hle : (t : ℝ) ≤ gromovProduct a b e + c
  · exact Or.inl (rough_triangle_slim_half hY hc hab0 habN hae0 haeN hγab hγae ht hle)
  · right
    have hdae := (rough_geodesic_zero hae0 le_rfl hγae).1; rw [haeN] at hdae
    have ht_rev : ((Nae - t : ℕ) : ℝ) ≤ gromovProduct e b a + c := by
      rw [Nat.cast_sub ht]; linarith [gromovProduct_add_gromovProduct₁₃ a b e]
    obtain ⟨s', _, hd'⟩ := rough_triangle_slim_half hY hc (a := e) (b := b) (e := a)
      (Nab := Nbe) (Nae := Nae) (γab := fun k ↦ γbe (Nbe - k)) (γae := fun k ↦ γae (Nae - k))
      (by simp [hbeN]) (by simp [hbe0]) (by simp [haeN]) (by simp [hae0])
      (rough_geodesic_rev hγbe) (rough_geodesic_rev hγae) (Nat.sub_le Nae t) ht_rev
    exact ⟨Nbe - s', Nat.sub_le Nbe s', by simpa only [Nat.sub_sub_self ht] using hd'⟩

private lemma isGromovHyperbolicWith_of_rough_triangles_slim {c Δ : ℝ} {X : Type*}
    [PseudoMetricSpace X] (hX : IsRoughlyGeodesicWith c X) (hΔ : 0 ≤ Δ)
    (hslim : ∀ {a b e : X} {Nab Nbe Nae : ℕ} {γab γbe γae : ℕ → X},
      γab 0 = a → γab Nab = b → γbe 0 = b → γbe Nbe = e → γae 0 = a → γae Nae = e →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab → |(j : ℝ) - (i : ℝ) - dist (γab i) (γab j)| ≤ c) →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nbe → |(j : ℝ) - (i : ℝ) - dist (γbe i) (γbe j)| ≤ c) →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nae → |(j : ℝ) - (i : ℝ) - dist (γae i) (γae j)| ≤ c) →
      ∀ t ≤ Nae, (∃ s ≤ Nab, dist (γae t) (γab s) ≤ Δ) ∨
        (∃ s ≤ Nbe, dist (γae t) (γbe s) ≤ Δ)) :
    IsGromovHyperbolicWith (3 * Δ + 7 * c + 2) X := by
  have hc : 0 ≤ c := hX.1
  refine ⟨by positivity, fun w x y z ↦ ?_⟩
  let M : ℝ := min (gromovProduct w x y) (gromovProduct w y z)
  by_cases hM_small : M ≤ 3 * Δ + 7 * c + 2
  · linarith [gromovProduct_nonneg w x z]
  push Not at hM_small
  obtain ⟨Nwx, γwx, hwx0, hwxN, hγwx⟩ := hX.2 w x
  obtain ⟨Nwy, γwy, hwy0, hwyN, hγwy⟩ := hX.2 w y
  obtain ⟨Nwz, γwz, hwz0, hwzN, hγwz⟩ := hX.2 w z
  obtain ⟨Nxy, γxy, hxy0, hxyN, hγxy⟩ := hX.2 x y
  obtain ⟨Nzy, γzy, hzy0, hzyN, hγzy⟩ := hX.2 z y
  let t : ℕ := ⌊M - Δ - 3 * c - 1⌋₊
  have ht_hi : (t : ℝ) ≤ M - Δ - 3 * c - 1 := Nat.floor_le (by linarith)
  have ht_lo : M - Δ - 3 * c - 2 < (t : ℝ) := by
    linarith [Nat.lt_floor_add_one (M - Δ - 3 * c - 1)]
  have ht_Nwy : t ≤ Nwy := by
    have hM_wy : M ≤ dist w y := (min_le_left _ _).trans (gromovProduct_le_dist_right w x y)
    have hd_wy := (rough_geodesic_zero hwy0 le_rfl hγwy).2; rw [hwyN] at hd_wy
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (t : ℝ) < (Nwy : ℝ) + 1))
  have hd_wp := rough_geodesic_zero hwy0 ht_Nwy hγwy
  have hnot_opp : ∀ {a : X} {Nay : ℕ} {γay : ℕ → X},
      M ≤ gromovProduct w a y → γay 0 = a → γay Nay = y →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nay → |(j : ℝ) - (i : ℝ) - dist (γay i) (γay j)| ≤ c) →
      ¬ ∃ s ≤ Nay, dist (γwy t) (γay s) ≤ Δ := by
    rintro a Nay γay hMay hay0 hayN hγay ⟨s, hsN, hds⟩
    have haq := (rough_geodesic_zero hay0 hsN hγay).2
    have hay := (rough_geodesic_zero hay0 le_rfl hγay).1; rw [hayN] at hay
    have hqy := (abs_sub_le_iff.mp (hγay hsN le_rfl)).2; rw [hayN] at hqy
    linarith [dist_triangle4 w (γwy t) (γay s) a, dist_triangle4 w (γwy t) (γay s) y,
      gromovProduct_eq w a y, dist_comm (γay s) a]
  have hslim₁ := hslim hwx0 hwxN hxy0 hxyN hwy0 hwyN hγwx hγxy hγwy t ht_Nwy
  obtain ⟨u, huN, hdu⟩ := hslim₁.resolve_right (hnot_opp (min_le_left _ _) hxy0 hxyN hγxy)
  have hslim₂ := hslim hwz0 hwzN hzy0 hzyN hwy0 hwyN hγwz hγzy hγwy t ht_Nwy
  obtain ⟨v, hvN, hdv⟩ := hslim₂.resolve_right
    (hnot_opp ((min_le_right _ _).trans_eq (gromovProduct_comm w y z)) hzy0 hzyN hγzy)
  have hux : dist (γwx u) x ≤ dist w x - dist w (γwx u) + 3 * c := by
    have h1 := (abs_sub_le_iff.mp (hγwx huN le_rfl)).2; rw [hwxN] at h1
    have h2 := (rough_geodesic_zero hwx0 le_rfl hγwx).1; rw [hwxN] at h2
    linarith [(rough_geodesic_zero hwx0 huN hγwx).2]
  have hvz : dist (γwz v) z ≤ dist w z - dist w (γwz v) + 3 * c := by
    have h1 := (abs_sub_le_iff.mp (hγwz hvN le_rfl)).2; rw [hwzN] at h1
    have h2 := (rough_geodesic_zero hwz0 le_rfl hγwz).1; rw [hwzN] at h2
    linarith [(rough_geodesic_zero hwz0 hvN hγwz).2]
  have hd_wu : (t : ℝ) - c - Δ ≤ dist w (γwx u) := by
    linarith [dist_triangle w (γwx u) (γwy t), dist_comm (γwx u) (γwy t)]
  have hd_wv : (t : ℝ) - c - Δ ≤ dist w (γwz v) := by
    linarith [dist_triangle w (γwz v) (γwy t), dist_comm (γwz v) (γwy t)]
  have hd_xz : dist x z ≤ dist w x + dist w z - 2 * (t : ℝ) + 4 * Δ + 8 * c := by
    linarith [dist_triangle4 x (γwx u) (γwz v) z, dist_triangle (γwx u) (γwy t) (γwz v),
      dist_comm x (γwx u), dist_comm (γwx u) (γwy t)]
  linarith [gromovProduct_eq w x z]

section
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pullback of qualitative Gromov hyperbolicity along a quasi-isometric embedding between roughly
geodesic pseudometric spaces. -/
theorem IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic
    [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y] [IsGromovHyperbolic Y] {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) : IsGromovHyperbolic X := by
  obtain ⟨cX, hcX⟩ := IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := X)
  obtain ⟨cY, hcY⟩ := IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := Y)
  obtain ⟨δ, hδY⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := Y)
  have hL : 1 ≤ L := hf.one_le
  have hL_pos : 0 < L := hf.pos
  have hC : 0 ≤ C := hf.nonneg
  let C' : ℝ := L * cX + C
  obtain ⟨H', hH', hmorse⟩ := exists_hausdorff_morse_bound hδY hcY.1 hL
    (by have := hcX.1; positivity : 0 ≤ C')
  let ΔY : ℝ := 4 * δ + 9 * cY
  have hΔY : ΔY = 4 * δ + 9 * cY := rfl
  let ΔX : ℝ := L * (2 * H' + ΔY + C)
  have hΔX : 0 ≤ ΔX := by have := hδY.nonneg; have := hcY.1; positivity
  have hqg : ∀ {N : ℕ} {σ : ℕ → X},
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (σ i) (σ j)| ≤ cX) →
      ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N →
        L⁻¹ * ((j : ℝ) - (i : ℝ)) - C' ≤ dist (f (σ i)) (f (σ j)) ∧
          dist (f (σ i)) (f (σ j)) ≤ L * ((j : ℝ) - (i : ℝ)) + C' := by
    intro N σ hσ i j hij hjN
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hσ hij hjN)
    have hinv_le : L⁻¹ * cX ≤ L * cX :=
      mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hL).trans hL) hcX.1
    have hmul_lo := mul_le_mul_of_nonneg_left
      (show (j : ℝ) - (i : ℝ) - cX ≤ dist (σ i) (σ j) by linarith) (inv_nonneg.mpr hL_pos.le)
    have hmul_hi := mul_le_mul_of_nonneg_left
      (show dist (σ i) (σ j) ≤ (j : ℝ) - (i : ℝ) + cX by linarith) hL_pos.le
    exact ⟨by simp only [C']; linarith [hf.le_dist (σ i) (σ j)],
      by simp only [C']; linarith [hf.dist_le (σ i) (σ j)]⟩
  refine (isGromovHyperbolicWith_of_rough_triangles_slim hcX hΔX ?_).isGromovHyperbolic
  intro a b e Nab Nbe Nae σab σbe σae hab0 habN hbe0 hbeN hae0 haeN hσab hσbe hσae t ht
  obtain ⟨Mab, γab, hγab0, hγabM, hγab⟩ := hcY.2 (f a) (f b)
  obtain ⟨Mbe, γbe, hγbe0, hγbeM, hγbe⟩ := hcY.2 (f b) (f e)
  obtain ⟨Mae, γae, hγae0, hγaeM, hγae⟩ := hcY.2 (f a) (f e)
  obtain ⟨u, huM, hdu⟩ := (hmorse Mae Nae γae (fun i ↦ f (σae i))
    (by simp [hγae0, hae0]) (by simp [hγaeM, haeN]) hγae (hqg hσae)).2 t ht
  rcases rough_triangle_slim hδY hcY.1 hγab0 hγabM hγbe0 hγbeM hγae0 hγaeM hγab hγbe hγae huM with
    ⟨v, hvM, hdv⟩ | ⟨v, hvM, hdv⟩
  · obtain ⟨s, hsN, hds⟩ := (hmorse Mab Nab γab (fun i ↦ f (σab i))
      (by simp [hγab0, hab0]) (by simp [hγabM, habN]) hγab (hqg hσab)).1 v hvM
    exact Or.inl ⟨s, hsN, le_mul_of_inv_mul_le hL_pos (by
      linarith [dist_triangle4 (f (σae t)) (γae u) (γab v) (f (σab s)),
        hf.le_dist (σae t) (σab s)])⟩
  · obtain ⟨s, hsN, hds⟩ := (hmorse Mbe Nbe γbe (fun i ↦ f (σbe i))
      (by simp [hγbe0, hbe0]) (by simp [hγbeM, hbeN]) hγbe (hqg hσbe)).1 v hvM
    exact Or.inr ⟨s, hsN, le_mul_of_inv_mul_le hL_pos (by
      linarith [dist_triangle4 (f (σae t)) (γae u) (γbe v) (f (σbe s)),
        hf.le_dist (σae t) (σbe s)])⟩

/-- Quasi-isometries between roughly geodesic pseudometric spaces preserve Gromov hyperbolicity. -/
theorem IsQuasiIsometry.isGromovHyperbolic_iff [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y]
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f) :
    IsGromovHyperbolic X ↔ IsGromovHyperbolic Y := by
  refine ⟨fun _ ↦ ?_,
    fun _ ↦ hf.isQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic⟩
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact hg.isQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic

/-- Quasi-isometric roughly geodesic pseudometric spaces share Gromov hyperbolicity. -/
theorem IsQuasiIsometric.isGromovHyperbolic_iff [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y]
    (h : IsQuasiIsometric X Y) : IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
  let ⟨_, _, _, hf⟩ := h; hf.isGromovHyperbolic_iff

/-- Any $(1, C)$-quasi-isometry (rough isometry) between arbitrary pseudometric spaces preserves
non-elementary Gromov hyperbolicity. -/
theorem IsQuasiIsometry.isNonElementaryHyperbolic_iff_of_one {C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry 1 C f) :
    IsNonElementaryHyperbolic X ↔ IsNonElementaryHyperbolic Y := by
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  have hf_r : IsRoughIsometricEmbedding C f :=
    isRoughIsometricEmbedding_iff.mpr hf.isQuasiIsometricEmbedding
  have hg_r : IsRoughIsometricEmbedding (3 * 1 * C) g :=
    isRoughIsometricEmbedding_iff.mpr hg.isQuasiIsometricEmbedding
  have hhyp : IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
    ⟨fun _ ↦ hg_r.isGromovHyperbolic, fun _ ↦ hf_r.isGromovHyperbolic⟩
  exact Metric.isNonElementaryHyperbolic_iff.trans <|
    (and_congr hhyp hf.isElementarilyEmbeddable_iff.not).trans
      Metric.isNonElementaryHyperbolic_iff.symm

/-- Quasi-isometries between roughly geodesic pseudometric spaces preserve non-elementary Gromov
hyperbolicity. -/
theorem IsQuasiIsometry.isNonElementaryHyperbolic_iff [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y]
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f) :
    IsNonElementaryHyperbolic X ↔ IsNonElementaryHyperbolic Y :=
  Metric.isNonElementaryHyperbolic_iff.trans <|
    (and_congr hf.isGromovHyperbolic_iff hf.isElementarilyEmbeddable_iff.not).trans
      Metric.isNonElementaryHyperbolic_iff.symm

/-- Quasi-isometric roughly geodesic spaces share non-elementary Gromov hyperbolicity. -/
theorem IsQuasiIsometric.isNonElementaryHyperbolic_iff [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y]
    (h : IsQuasiIsometric X Y) :
    IsNonElementaryHyperbolic X ↔ IsNonElementaryHyperbolic Y :=
  let ⟨_, _, _, hf⟩ := h; hf.isNonElementaryHyperbolic_iff

end
end MorseAndHyperbolicityInvariance
section Witnesses

/-- The integer lattice $\mathbb{Z}$ is not non-elementarily Gromov hyperbolic. -/
theorem not_isNonElementaryHyperbolic_int : ¬ IsNonElementaryHyperbolic ℤ :=
  fun h ↦ h.not_isElementarilyEmbeddable isElementarilyEmbeddable_int

/-- Infinite three-ray star tree obtained by gluing three copies of $\mathbb{N}$ at $(0, 0)$. -/
def ThreeRayStar : Type := {p : Fin 3 × ℕ // p.2 = 0 → p.1 = 0}

private def threeRayPt (b : Fin 3) (n : ℕ) : ThreeRayStar :=
  if hn : n = 0 then ⟨(0, 0), fun _ ↦ rfl⟩ else ⟨(b, n), fun h ↦ absurd h hn⟩

/-- Tree metric space structure on `Metric.ThreeRayStar`. -/
instance instMetricSpaceThreeRayStar : MetricSpace ThreeRayStar where
  dist x y :=
    if x.val.1 = y.val.1 then |(x.val.2 : ℝ) - (y.val.2 : ℝ)| else (x.val.2 : ℝ) + (y.val.2 : ℝ)
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x.val.1 = y.val.1
    · simp only [h, ↓reduceIte, abs_sub_comm]
    · simp only [h, Ne.symm h, ↓reduceIte, add_comm]
  dist_triangle x y z := by
    have ⟨hx, hy, hz⟩ : (0 : ℝ) ≤ x.val.2 ∧ (0 : ℝ) ≤ y.val.2 ∧ (0 : ℝ) ≤ z.val.2 :=
      ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
    split_ifs with hxz hxy hyz hyz hxy hyz hyz
    · exact abs_sub_le _ _ _
    · exact absurd (hxy.symm.trans hxz) hyz
    · exact absurd (hxz.trans hyz.symm) hxy
    · have h1 : -((x.val.2 : ℝ) + (z.val.2 : ℝ)) ≤ (x.val.2 : ℝ) - (z.val.2 : ℝ) := by linarith
      have h2 : (x.val.2 : ℝ) - (z.val.2 : ℝ) ≤ (x.val.2 : ℝ) + (z.val.2 : ℝ) := by linarith
      linarith [abs_le.mpr ⟨h1, h2⟩]
    · exact absurd (hxy.trans hyz) hxz
    · linarith [le_abs_self ((x.val.2 : ℝ) - (y.val.2 : ℝ))]
    · linarith [le_abs_self ((z.val.2 : ℝ) - (y.val.2 : ℝ)),
        abs_sub_comm (y.val.2 : ℝ) (z.val.2 : ℝ)]
    · linarith
  eq_of_dist_eq_zero := by
    intro x y h0
    change (if x.val.1 = y.val.1 then |(x.val.2 : ℝ) - (y.val.2 : ℝ)|
      else (x.val.2 : ℝ) + (y.val.2 : ℝ)) = 0 at h0
    by_cases h : x.val.1 = y.val.1
    · simp only [h, ↓reduceIte, abs_eq_zero, sub_eq_zero, Nat.cast_inj] at h0
      exact Subtype.ext (Prod.ext h h0)
    · simp only [h, ↓reduceIte] at h0
      have hnat : x.val.2 + y.val.2 = 0 := by exact_mod_cast h0
      have ⟨hx0, hy0⟩ : x.val.2 = 0 ∧ y.val.2 = 0 := by omega
      exact absurd ((x.property hx0).trans (y.property hy0).symm) h

private lemma dist_threeRayStar_def (x y : ThreeRayStar) :
    dist x y = if x.val.1 = y.val.1 then |(x.val.2 : ℝ) - (y.val.2 : ℝ)|
      else (x.val.2 : ℝ) + (y.val.2 : ℝ) := rfl

private lemma threeRayPt_depth (b : Fin 3) (n : ℕ) : (threeRayPt b n).val.2 = n := by
  by_cases hn : n = 0 <;> simp [threeRayPt, hn]

private lemma threeRayPt_eq_self (x : ThreeRayStar) : threeRayPt x.val.1 x.val.2 = x := by
  by_cases hx0 : x.val.2 = 0
  · refine Subtype.ext (Prod.ext ?_ (threeRayPt_depth _ _))
    rw [hx0, x.property hx0]; rfl
  · exact Subtype.ext (Prod.ext (by simp [threeRayPt, hx0]) (threeRayPt_depth _ _))

private lemma dist_threeRayPt_same (b : Fin 3) (m n : ℕ) :
    dist (threeRayPt b m) (threeRayPt b n) = |(m : ℝ) - (n : ℝ)| := by
  rw [dist_threeRayStar_def, threeRayPt_depth, threeRayPt_depth]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [threeRayPt, hm, hn]

private lemma dist_threeRayPt_diff {b₁ b₂ : Fin 3} (hb : b₁ ≠ b₂) (m n : ℕ) :
    dist (threeRayPt b₁ m) (threeRayPt b₂ n) = (m : ℝ) + (n : ℝ) := by
  rw [dist_threeRayStar_def, threeRayPt_depth, threeRayPt_depth]
  by_cases hm : m = 0
  · subst hm; split_ifs <;> simp
  · by_cases hn : n = 0
    · subst hn; split_ifs <;> simp
    · simp [threeRayPt, hm, hn, hb]

private lemma dist_threeRayPath {b₁ b₂ : Fin 3} (hb : b₁ ≠ b₂) (nx : ℕ) {i j : ℕ} (hij : i ≤ j) :
    dist (if i ≤ nx then threeRayPt b₁ (nx - i) else threeRayPt b₂ (i - nx))
      (if j ≤ nx then threeRayPt b₁ (nx - j) else threeRayPt b₂ (j - nx)) = (j : ℝ) - (i : ℝ) := by
  have hij_r : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  by_cases hi : i ≤ nx <;> by_cases hj : j ≤ nx
  · simp only [hi, hj, ↓reduceIte, dist_threeRayPt_same, Nat.cast_sub hi, Nat.cast_sub hj]
    rw [show ((nx : ℝ) - (i : ℝ)) - ((nx : ℝ) - (j : ℝ)) = (j : ℝ) - (i : ℝ) by ring,
      abs_of_nonneg hij_r]
  · simp only [hi, hj, ↓reduceIte, dist_threeRayPt_diff hb,
      Nat.cast_sub hi, Nat.cast_sub (not_le.mp hj).le]; ring
  · exact absurd (hij.trans hj) hi
  · simp only [hi, hj, ↓reduceIte, dist_threeRayPt_same,
      Nat.cast_sub (not_le.mp hi).le, Nat.cast_sub (not_le.mp hj).le]
    rw [show ((i : ℝ) - (nx : ℝ)) - ((j : ℝ) - (nx : ℝ)) = -((j : ℝ) - (i : ℝ)) by ring,
      abs_neg, abs_of_nonneg hij_r]

/-- `Metric.ThreeRayStar` is nontrivial. -/
instance instNontrivialThreeRayStar : Nontrivial ThreeRayStar :=
  ⟨threeRayPt 0 0, threeRayPt 0 1, fun h ↦ by
    have := congrArg (fun x : ThreeRayStar ↦ x.val.2) h; simp [threeRayPt_depth] at this⟩

/-- The three-ray star tree `Metric.ThreeRayStar` is $0$-roughly geodesic. -/
theorem isRoughlyGeodesicWith_zero_threeRayStar : IsRoughlyGeodesicWith 0 ThreeRayStar := by
  refine ⟨le_rfl, fun x y ↦ ?_⟩
  let bx := x.val.1; let nx := x.val.2; let by_ := y.val.1; let ny := y.val.2
  have hx_self : threeRayPt bx nx = x := threeRayPt_eq_self x
  have hy_self : threeRayPt by_ ny = y := threeRayPt_eq_self y
  by_cases hray : bx = by_
  · by_cases hle : nx ≤ ny
    · refine ⟨ny - nx, fun i ↦ threeRayPt bx (nx + i), by simp [hx_self],
        by dsimp only; rw [Nat.add_sub_of_le hle, hray, hy_self], fun i j hij _ ↦ ?_⟩
      rw [dist_threeRayPt_same]; push_cast
      rw [show ((nx : ℝ) + (i : ℝ)) - ((nx : ℝ) + (j : ℝ)) = -((j : ℝ) - (i : ℝ)) by ring,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)), sub_self, abs_zero]
    · have hge : ny ≤ nx := (not_le.mp hle).le
      refine ⟨nx - ny, fun i ↦ threeRayPt bx (nx - i), by simp [hx_self],
        by dsimp only; rw [Nat.sub_sub_self hge, hray, hy_self], fun i j hij hjN ↦ ?_⟩
      have hjx : j ≤ nx := hjN.trans (Nat.sub_le _ _)
      rw [dist_threeRayPt_same, Nat.cast_sub (hij.trans hjx), Nat.cast_sub hjx,
        show ((nx : ℝ) - (i : ℝ)) - ((nx : ℝ) - (j : ℝ)) = (j : ℝ) - (i : ℝ) by ring,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)), sub_self, abs_zero]
  · refine ⟨nx + ny, fun i ↦ if i ≤ nx then threeRayPt bx (nx - i) else threeRayPt by_ (i - nx),
      by simp [hx_self], ?_, fun i j hij _ ↦ by
        rw [dist_threeRayPath hray nx hij, sub_self, abs_zero]⟩
    dsimp only
    by_cases hy0 : ny = 0
    · simp only [hy0, Nat.add_zero, le_rfl, ↓reduceIte, Nat.sub_self]
      rw [← hy_self, hy0]; rfl
    · have hnot : ¬ (nx + ny ≤ nx) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, hy_self]

/-- `Metric.ThreeRayStar` is roughly geodesic. -/
instance instIsRoughlyGeodesicThreeRayStar : IsRoughlyGeodesic ThreeRayStar :=
  isRoughlyGeodesicWith_zero_threeRayStar.isRoughlyGeodesic

/-- The three-ray star tree `Metric.ThreeRayStar` is $0$-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_threeRayStar : IsGromovHyperbolicWith 0 ThreeRayStar := by
  let o : ThreeRayStar := threeRayPt 0 0
  have hdo : ∀ x : ThreeRayStar, dist o x = (x.val.2 : ℝ) := fun x ↦ by
    rw [dist_threeRayStar_def, show o.val.2 = 0 from threeRayPt_depth 0 0]
    split_ifs <;> simp
  have hgp_o : ∀ x y : ThreeRayStar, gromovProduct o x y =
      if x.val.1 = y.val.1 then min (x.val.2 : ℝ) (y.val.2 : ℝ) else 0 := fun x y ↦ by
    rw [gromovProduct_eq, hdo x, hdo y, dist_threeRayStar_def]
    by_cases h : x.val.1 = y.val.1
    · simp only [h, ↓reduceIte]
      rcases le_total (x.val.2 : ℝ) (y.val.2 : ℝ) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
    · simp only [h, ↓reduceIte]; ring
  have hbase : IsGromovHyperbolicWith (2 * 0) ThreeRayStar := by
    refine IsGromovHyperbolicWith.of_basepoint le_rfl o fun x y z ↦ ?_
    rw [sub_zero, hgp_o x y, hgp_o y z, hgp_o x z]
    have hnn : 0 ≤ (if x.val.1 = z.val.1 then min (x.val.2 : ℝ) (z.val.2 : ℝ) else 0) := by
      split_ifs <;> positivity
    by_cases hxy : x.val.1 = y.val.1
    · by_cases hyz : y.val.1 = z.val.1
      · have hxz : x.val.1 = z.val.1 := hxy.trans hyz
        simp only [hxy, hyz, ↓reduceIte]
        exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
      · simp only [hyz, ↓reduceIte]; exact (min_le_right _ 0).trans hnn
    · simp only [hxy, ↓reduceIte]; exact (min_le_left 0 _).trans hnn
  simpa only [mul_zero] using hbase

/-- `Metric.ThreeRayStar` is Gromov hyperbolic. -/
instance instIsGromovHyperbolicThreeRayStar : IsGromovHyperbolic ThreeRayStar :=
  isGromovHyperbolicWith_zero_threeRayStar.isGromovHyperbolic

/-- `Metric.ThreeRayStar` is not elementarily embeddable into $\mathbb{R}$. -/
theorem not_isElementarilyEmbeddable_threeRayStar : ¬ IsElementarilyEmbeddable ThreeRayStar := by
  rintro ⟨L, C, f, hf⟩
  have hL_pos : 0 < L := hf.pos
  let R : ℕ := ⌈L * (L + 2 * C + 1)⌉₊ + 1
  have hR_gt : L * (L + 2 * C + 1) < (R : ℝ) := by
    have h := Nat.le_ceil (L * (L + 2 * C + 1)); push_cast [R]; linarith
  have h_obs : ∀ {b₁ b₂ b₃ : Fin 3}, b₁ ≠ b₂ → b₂ ≠ b₃ → b₁ ≠ b₃ →
      f (threeRayPt b₁ R) ≤ f (threeRayPt b₂ R) →
      f (threeRayPt b₂ R) ≤ f (threeRayPt b₃ R) → False := by
    intro b₁ b₂ b₃ hb₁₂ hb₂₃ hb₁₃ hle₁₂ hle₂₃
    let γ : ℕ → ThreeRayStar := fun i ↦
      if i ≤ R then threeRayPt b₁ (R - i) else threeRayPt b₃ (i - R)
    have hγ0 : γ 0 = threeRayPt b₁ R := by simp [γ]
    have hγ2R : γ (2 * R) = threeRayPt b₃ R := by
      have hnot : ¬ (2 * R ≤ R) := by omega
      simp [γ, hnot, show 2 * R - R = R by omega]
    have hd_b₂ : ∀ i ≤ 2 * R, (R : ℝ) ≤ dist (γ i) (threeRayPt b₂ R) := fun i _ ↦ by
      by_cases hi : i ≤ R
      · simp only [γ, hi, ↓reduceIte, dist_threeRayPt_diff hb₁₂]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      · simp only [γ, hi, ↓reduceIte, dist_threeRayPt_diff hb₂₃.symm]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hd_step : ∀ i < 2 * R, dist (γ i) (γ (i + 1)) ≤ 1 := fun i _ ↦ by
      have h := dist_threeRayPath hb₁₃ R (Nat.le_add_right i 1)
      push_cast at h; linarith
    have hbound : L⁻¹ * (R : ℝ) - C ≤ L + C := by
      by_cases hend : f (γ (2 * R)) ≤ f (threeRayPt b₂ R)
      · have heq : f (γ (2 * R)) = f (threeRayPt b₂ R) := le_antisymm hend (hγ2R ▸ hle₂₃)
        have hlo := hf.le_dist (γ (2 * R)) (threeRayPt b₂ R)
        have hmul := mul_le_mul_of_nonneg_left (hd_b₂ (2 * R) le_rfl) (inv_nonneg.mpr hL_pos.le)
        rw [heq, dist_self] at hlo; linarith [hf.one_le, hf.nonneg]
      · obtain ⟨i, hi2R, hlo_i, hhi_not⟩ := exists_lt_of_zero_of_not (2 * R)
          (P := fun i ↦ f (γ i) ≤ f (threeRayPt b₂ R)) (hγ0 ▸ hle₁₂) hend
        have hhi_i : f (threeRayPt b₂ R) < f (γ (i + 1)) := not_le.mp hhi_not
        have hf_step : dist (f (γ i)) (f (γ (i + 1))) ≤ L + C := by
          linarith [hf.dist_le (γ i) (γ (i + 1)),
            mul_le_mul_of_nonneg_left (hd_step i hi2R) hL_pos.le]
        have hf_b₂ : dist (f (γ i)) (f (threeRayPt b₂ R)) ≤ L + C := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at hf_step
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        have hmul := mul_le_mul_of_nonneg_left (hd_b₂ i hi2R.le) (inv_nonneg.mpr hL_pos.le)
        linarith [hf.le_dist (γ i) (threeRayPt b₂ R)]
    linarith [le_mul_of_inv_mul_le hL_pos (show L⁻¹ * (R : ℝ) ≤ L + 2 * C by linarith)]
  rcases le_total (f (threeRayPt 0 R)) (f (threeRayPt 1 R)) with h01 | h10
  · rcases le_total (f (threeRayPt 1 R)) (f (threeRayPt 2 R)) with h12 | h21
    · exact h_obs (b₁ := 0) (b₂ := 1) (b₃ := 2) (by decide) (by decide) (by decide) h01 h12
    · rcases le_total (f (threeRayPt 0 R)) (f (threeRayPt 2 R)) with h02 | h20
      · exact h_obs (b₁ := 0) (b₂ := 2) (b₃ := 1) (by decide) (by decide) (by decide) h02 h21
      · exact h_obs (b₁ := 2) (b₂ := 0) (b₃ := 1) (by decide) (by decide) (by decide) h20 h01
  · rcases le_total (f (threeRayPt 0 R)) (f (threeRayPt 2 R)) with h02 | h20
    · exact h_obs (b₁ := 1) (b₂ := 0) (b₃ := 2) (by decide) (by decide) (by decide) h10 h02
    · rcases le_total (f (threeRayPt 1 R)) (f (threeRayPt 2 R)) with h12 | h21
      · exact h_obs (b₁ := 1) (b₂ := 2) (b₃ := 0) (by decide) (by decide) (by decide) h12 h20
      · exact h_obs (b₁ := 2) (b₂ := 1) (b₃ := 0) (by decide) (by decide) (by decide) h21 h10

/-- `Metric.ThreeRayStar` is non-elementarily Gromov hyperbolic. -/
instance instIsNonElementaryHyperbolicThreeRayStar : IsNonElementaryHyperbolic ThreeRayStar where
  not_isElementarilyEmbeddable := not_isElementarilyEmbeddable_threeRayStar

end Witnesses

end Metric

end
