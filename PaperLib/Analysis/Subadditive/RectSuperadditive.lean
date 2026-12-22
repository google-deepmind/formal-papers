module

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positive-Index Superadditivity and Two-Dimensional Rectangular Fekete Convergence

In lattice combinatorics, symbolic dynamics, and statistical mechanics on planar strips and grids,
counting functions $f(m, n)$ on $m \times n$ rectangles are supermultiplicative along horizontal
and vertical concatenation ($f(m_1, n) f(m_2, n) \le f(m_1 + m_2, n)$ and
$f(m, n_1) f(m, n_2) \le f(m, n_1 + n_2)$ for $m, m_i, n, n_i \ge 1$), so $u(m, n) = \log f(m, n)$
is rectangularly superadditive. This module develops:

1. **One-dimensional positive-index superadditivity and supermultiplicativity**:
   `Subadditive.PosSuperadditive` and `Subadditive.PosSupermultiplicative`, negation/logarithmic
   bridges, and Fekete convergence (`tendsto_div_sSup`, `tendsto_rpow_sSup`,
   `tendsto_rpow_mul_sSup`).
2. **Bivariate rectangular superadditivity and supermultiplicativity**:
   `Subadditive.PosRectSuperadditive` and `Subadditive.PosRectSupermultiplicative`, logarithmic
   bridge, integer-multiple bounds (`apply_mul_left_ge`, `apply_mul_right_ge`, `apply_mul_ge`), and
   monotonicity (`mono`).
3. **Two-dimensional rectangular Fekete convergence**:
   `Subadditive.rectSup`, `Subadditive.rowSup`, `Subadditive.rectGrowthConst`, and
   `Subadditive.rowGrowthConst`, with joint `atTop ×ˢ atTop`, fixed-width row, and strip-to-plane
   convergence plus explicit bounds.
4. **Boundary-shift sandwich transfers and separation witnesses**:
   `Subadditive.tendsto_rpow_of_sandwich_rect`, `Subadditive.tendsto_rpow_of_sandwich_row`,
   `Subadditive.tendsto_rowLimit_of_sandwich`, `Subadditive.posRectSupermultiplicative_two_pow_mul`,
   `Subadditive.rectGrowthConst_two_pow_mul`, and
   `Subadditive.not_posRectSupermultiplicative_two_pow_add`.

## Main declarations

* `Subadditive.PosSuperadditive`, `Subadditive.PosSupermultiplicative`,
  `Subadditive.PosSuperadditive.tendsto_div_sSup`,
  `Subadditive.PosSupermultiplicative.tendsto_rpow_sSup`,
  `Subadditive.PosSupermultiplicative.tendsto_rpow_mul_sSup`.
* `Subadditive.PosRectSuperadditive`, `Subadditive.PosRectSupermultiplicative`,
  `Subadditive.rectSup`, `Subadditive.rowSup`, `Subadditive.rectGrowthConst`,
  `Subadditive.rowGrowthConst`.
* `Subadditive.PosRectSuperadditive.tendsto_div_rectSup`,
  `Subadditive.PosRectSuperadditive.tendsto_div_rowSup`,
  `Subadditive.PosRectSuperadditive.tendsto_rowSup_rectSup`,
  `Subadditive.PosRectSupermultiplicative.tendsto_rpow_rectGrowthConst`,
  `Subadditive.PosRectSupermultiplicative.tendsto_rpow_rowGrowthConst`,
  `Subadditive.PosRectSupermultiplicative.tendsto_rowGrowthConst_rectGrowthConst`.
* `Subadditive.tendsto_rpow_of_sandwich_rect`, `Subadditive.tendsto_rpow_of_sandwich_row`,
  `Subadditive.tendsto_rowLimit_of_sandwich`,
  `Subadditive.posRectSupermultiplicative_two_pow_mul`,
  `Subadditive.rectGrowthConst_two_pow_mul`,
  `Subadditive.not_posRectSupermultiplicative_two_pow_add`.

## References

* Stephan Mertens, *Domination Polynomials of the Grid, the Cylinder, the Torus, and the King
  Graph*, arXiv:2408.08053 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Subadditive

/-! ### 1. One-dimensional positive-index superadditivity and supermultiplicativity -/

section OneDim

/-- A function $u : \alpha \to \beta$ is *positive-index superadditive* if
$u(m) + u(n) \le u(m + n)$ for all $m, n$ satisfying $1 \le m$ and $1 \le n$. -/
def PosSuperadditive {α β : Type*} [Add α] [One α] [LE α] [Add β] [LE β] (u : α → β) : Prop :=
  ∀ m n, 1 ≤ m → 1 ≤ n → u m + u n ≤ u (m + n)

/-- Definitional equality expanding `Subadditive.PosSuperadditive u`. -/
theorem posSuperadditive_def {α β : Type*} [Add α] [One α] [LE α] [Add β] [LE β] (u : α → β) :
    PosSuperadditive u = (∀ m n, 1 ≤ m → 1 ≤ n → u m + u n ≤ u (m + n)) := rfl

/-- Unfolding equivalence for `Subadditive.PosSuperadditive u`. -/
@[simp, grind =] theorem posSuperadditive_iff {α β : Type*} [Add α] [One α] [LE α] [Add β] [LE β]
    {u : α → β} : PosSuperadditive u ↔ ∀ m n, 1 ≤ m → 1 ≤ n → u m + u n ≤ u (m + n) := Iff.rfl

/-- A function $f : \alpha \to \beta$ is *positive-index supermultiplicative* if
$f(m) f(n) \le f(m + n)$ for all $m, n$ satisfying $1 \le m$ and $1 \le n$. -/
def PosSupermultiplicative {α β : Type*} [Add α] [One α] [LE α] [Mul β] [LE β] (f : α → β) :
    Prop :=
  ∀ m n, 1 ≤ m → 1 ≤ n → f m * f n ≤ f (m + n)

/-- Definitional equality expanding `Subadditive.PosSupermultiplicative f`. -/
theorem posSupermultiplicative_def {α β : Type*} [Add α] [One α] [LE α] [Mul β] [LE β]
    (f : α → β) :
    PosSupermultiplicative f = (∀ m n, 1 ≤ m → 1 ≤ n → f m * f n ≤ f (m + n)) := rfl

/-- Unfolding equivalence for `Subadditive.PosSupermultiplicative f`. -/
@[simp, grind =] theorem posSupermultiplicative_iff {α β : Type*} [Add α] [One α] [LE α] [Mul β]
    [LE β] {f : α → β} :
    PosSupermultiplicative f ↔ ∀ m n, 1 ≤ m → 1 ≤ n → f m * f n ≤ f (m + n) := Iff.rfl

/-- Negation converts positive-index superadditivity into positive-index subadditivity. -/
theorem PosSuperadditive.posSubadditive_neg {α β : Type*} [Add α] [One α] [LE α] [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] {u : α → β} (hu : PosSuperadditive u) :
    PosSubadditive (-u) := by
  intro m n hm hn
  simpa only [Pi.neg_apply, ← neg_add] using neg_le_neg (hu m n hm hn)

/-- Taking logarithms converts positive-index supermultiplicativity (for positive sequences) into
positive-index superadditivity. -/
theorem PosSupermultiplicative.log_posSuperadditive {α : Type*} [Add α] [One α] [LE α]
    {f : α → ℝ} (hf : PosSupermultiplicative f) (hpos : ∀ n, 1 ≤ n → 0 < f n) :
    PosSuperadditive (fun n ↦ Real.log (f n)) := by
  intro m n hm hn
  have hfm : 0 < f m := hpos m hm
  have hfn : 0 < f n := hpos n hn
  rw [← Real.log_mul hfm.ne' hfn.ne']
  exact Real.log_le_log (mul_pos hfm hfn) (hf m n hm hn)

/-- Positive-index superadditive Fekete convergence: if $u : \mathbb{N} \to \mathbb{R}$ is
positive-index superadditive and $\{u(n) / n \mid n \ge 1\}$ is bounded above, then $u(n) / n$
converges to $\sup_{n \ge 1} u(n) / n$. -/
theorem PosSuperadditive.tendsto_div_sSup {u : ℕ → ℝ} (hu : PosSuperadditive u)
    (hbdd : BddAbove ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop
      (𝓝 (sSup ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1))) := by
  let a : ℕ → ℝ := posZeroExtend (-u)
  have ha_sub : Subadditive a := subadditive_posZeroExtend_iff.mpr hu.posSubadditive_neg
  obtain ⟨M, hM⟩ := hbdd
  have ha_bdd : BddBelow (range fun n : ℕ ↦ a n / (n : ℝ)) := by
    refine ⟨min 0 (-M), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a]
    · have hle : u n / (n : ℝ) ≤ M := hM ⟨n, hn, rfl⟩
      dsimp only
      have h_eq : a n / (n : ℝ) = -(u n / (n : ℝ)) := by
        simp [a, posZeroExtend_of_pos (-u) hn, neg_div]
      rw [h_eq]
      exact (min_le_right 0 (-M)).trans (neg_le_neg hle)
  have hlim := ha_sub.tendsto_lim ha_bdd
  have hS_ne : ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1).Nonempty :=
    (nonempty_Ici (a := (1 : ℕ))).image _
  have ha_lim_eq :
      ha_sub.lim = -sSup ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) := by
    have h_img :
        (fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1 =
          Neg.neg '' ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) := by
      ext y
      simp only [mem_image, mem_Ici]
      exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨u n / (n : ℝ), ⟨n, hn, rfl⟩,
        by simpa [a, posZeroExtend_of_pos (-u) hn, neg_div] using hy⟩,
        fun ⟨_, ⟨n, hn, rfl⟩, hy⟩ ↦ ⟨n, hn,
          by simpa [a, posZeroExtend_of_pos (-u) hn, neg_div] using hy⟩⟩
    have h_sInf :
        ha_sub.lim = sInf ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1) := by
      refine le_antisymm (le_csInf (h_img ▸ hS_ne.image _) fun _ ⟨n, hn, h⟩ ↦
        h ▸ ha_sub.lim_le_div ha_bdd (Nat.ne_of_gt hn)) ?_
      exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun n hn ↦
        csInf_le (ha_bdd.mono (image_subset_range _ _)) ⟨n, hn, rfl⟩)
    rw [h_sInf, h_img, Set.image_neg_eq_neg, Real.sInf_neg]
  have hneg : Tendsto (fun n : ℕ ↦ -(a n / (n : ℝ))) atTop
      (𝓝 (sSup ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1))) := by
    simpa [ha_lim_eq] using hlim.neg
  refine hneg.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  simp [a, posZeroExtend_of_pos (-u) hn, neg_div]

/-- Positive-index superadditive Fekete convergence under a linear upper bound $u(n) \le C n$
($n \ge 1$). -/
theorem PosSuperadditive.tendsto_div_sSup_of_le_mul {u : ℕ → ℝ} {C : ℝ} (hu : PosSuperadditive u)
    (hle : ∀ n : ℕ, 1 ≤ n → u n ≤ C * (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop
      (𝓝 (sSup ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1))) := by
  refine hu.tendsto_div_sSup ⟨C, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hle n hn)

private lemma rpow_eq_exp_log_div {x : ℝ} (hx : 0 < x) (d : ℝ) :
    x ^ d⁻¹ = Real.exp (Real.log x / d) := by
  rw [Real.rpow_def_of_pos hx, div_eq_mul_inv]

/-- Bounds $1 \le \sup_{n \ge 1} f(n)^{1/n} \le C$ for a sequence satisfying
$1 \le f(n) \le C^n$ for $n \ge 1$ ($1 \le C$). -/
theorem PosSupermultiplicative.sSup_rpow_bounds {f : ℕ → ℝ} {C : ℝ}
    (hge : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n)
    (hle : ∀ n : ℕ, 1 ≤ n → f n ≤ C ^ n) (hC : 1 ≤ C) :
    1 ≤ sSup ((fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1) ∧
    sSup ((fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1) ≤ C := by
  have hC_nonneg : 0 ≤ C := by linarith
  have h_le_C : ∀ n : ℕ, 1 ≤ n → (f n) ^ ((n : ℝ)⁻¹) ≤ C := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (f n) ^ ((n : ℝ)⁻¹) ≤ (C ^ n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by linarith [hge n hn]) (hle n hn) (by positivity)
    have h2 : (C ^ n) ^ ((n : ℝ)⁻¹) = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC_nonneg, mul_inv_cancel₀ hn_pos.ne',
        Real.rpow_one]
    exact h1.trans_eq h2
  have hbdd : BddAbove ((fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1) :=
    ⟨C, fun _ ⟨n, hn, h⟩ ↦ h ▸ h_le_C n hn⟩
  have hne : ((fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1).Nonempty :=
    (nonempty_Ici (a := (1 : ℕ))).image _
  refine ⟨?_, csSup_le hne fun _ ⟨n, hn, h⟩ ↦ h ▸ h_le_C n hn⟩
  exact (by simpa using hge 1 le_rfl : (1 : ℝ) ≤ (f 1) ^ (((1 : ℕ) : ℝ)⁻¹)).trans
    (le_csSup hbdd (mem_image_of_mem _ (self_mem_Ici (a := (1 : ℕ)))))

/-- Positive-index supermultiplicative Fekete convergence: if $f : \mathbb{N} \to \mathbb{R}$ is
positive-index supermultiplicative and $1 \le f(n) \le C^n$ ($n \ge 1$), then
$f(n)^{1/n} \to \sup_{n \ge 1} f(n)^{1/n}$. -/
theorem PosSupermultiplicative.tendsto_rpow_sSup {f : ℕ → ℝ} {C : ℝ}
    (hf : PosSupermultiplicative f) (hge : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n)
    (hle : ∀ n : ℕ, 1 ≤ n → f n ≤ C ^ n) :
    Tendsto (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (sSup ((fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1))) := by
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < f n := fun n hn ↦ lt_of_lt_of_le zero_lt_one (hge n hn)
  let u : ℕ → ℝ := fun n ↦ Real.log (f n)
  have hu : PosSuperadditive u := hf.log_posSuperadditive hpos
  have hu_bdd : BddAbove ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) := by
    refine ⟨Real.log C, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    simpa [u, Real.log_pow, mul_comm] using Real.log_le_log (hpos n hn) (hle n hn)
  have hlim_u := hu.tendsto_div_sSup hu_bdd
  have hne_u : ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1).Nonempty :=
    (nonempty_Ici (a := (1 : ℕ))).image _
  have h_img :
      (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1 =
        Real.exp '' ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) := by
    ext y
    simp only [mem_image, mem_Ici]
    exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨_, ⟨n, hn, rfl⟩,
      (rpow_eq_exp_log_div (hpos n hn) (n : ℝ)).symm.trans hy⟩,
      fun ⟨_, ⟨n, hn, rfl⟩, hy⟩ ↦ ⟨n, hn,
        (rpow_eq_exp_log_div (hpos n hn) (n : ℝ)).trans hy⟩⟩
  have hexp_sSup :
      Real.exp (sSup ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)) =
        sSup ((fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1) := by
    rw [h_img]
    exact Real.exp_monotone.map_csSup_of_continuousAt Real.continuous_exp.continuousAt hne_u hu_bdd
  have hlim_exp := (Real.continuous_exp.tendsto _).comp hlim_u
  rw [hexp_sSup] at hlim_exp
  exact hlim_exp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
    (rpow_eq_exp_log_div (hpos n hn) (n : ℝ)).symm)

/-- Fixed-width rescaled positive-index supermultiplicative Fekete convergence: for $m \ge 1$, if
$f : \mathbb{N} \to \mathbb{R}$ is positive-index supermultiplicative and $1 \le f(n) \le C^{m n}$
($n \ge 1$), then $f(n)^{1/(m n)} \to \sup_{n \ge 1} f(n)^{1/(m n)}$. -/
theorem PosSupermultiplicative.tendsto_rpow_mul_sSup {f : ℕ → ℝ} {C : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : PosSupermultiplicative f) (hge : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n)
    (hle : ∀ n : ℕ, 1 ≤ n → f n ≤ C ^ (m * n)) :
    Tendsto (fun n : ℕ ↦ (f n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) atTop
      (𝓝 (sSup ((fun n : ℕ ↦ (f n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) '' Set.Ici 1))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < f n := fun n hn ↦ lt_of_lt_of_le zero_lt_one (hge n hn)
  let v : ℕ → ℝ := fun n ↦ Real.log (f n) / (m : ℝ)
  have hv : PosSuperadditive v := fun n₁ n₂ hn₁ hn₂ ↦ by
    dsimp only [v]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hf.log_posSuperadditive hpos n₁ n₂ hn₁ hn₂) hm_pos.le
  have hv_bdd : BddAbove ((fun n : ℕ ↦ v n / (n : ℝ)) '' Set.Ici 1) := by
    refine ⟨Real.log C, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    dsimp only [v]
    rw [div_div, div_le_iff₀ (mul_pos hm_pos (Nat.cast_pos.mpr hn))]
    have hlog := Real.log_le_log (hpos n hn) (hle n hn)
    simpa [Real.log_pow, Nat.cast_mul, mul_comm] using hlog
  have hne_v : ((fun n : ℕ ↦ v n / (n : ℝ)) '' Set.Ici 1).Nonempty :=
    (nonempty_Ici (a := (1 : ℕ))).image _
  have h_img :
      (fun n : ℕ ↦ (f n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) '' Set.Ici 1 =
        Real.exp '' ((fun n : ℕ ↦ v n / (n : ℝ)) '' Set.Ici 1) := by
    ext y
    simp only [mem_image, mem_Ici, v, div_div]
    exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨_, ⟨n, hn, rfl⟩,
      (rpow_eq_exp_log_div (hpos n hn) ((m : ℝ) * (n : ℝ))).symm.trans hy⟩,
      fun ⟨_, ⟨n, hn, rfl⟩, hy⟩ ↦ ⟨n, hn,
        (rpow_eq_exp_log_div (hpos n hn) ((m : ℝ) * (n : ℝ))).trans hy⟩⟩
  have hexp_sSup :
      Real.exp (sSup ((fun n : ℕ ↦ v n / (n : ℝ)) '' Set.Ici 1)) =
        sSup ((fun n : ℕ ↦ (f n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) '' Set.Ici 1) := by
    rw [h_img]
    exact Real.exp_monotone.map_csSup_of_continuousAt Real.continuous_exp.continuousAt hne_v hv_bdd
  have hlim_exp := (Real.continuous_exp.tendsto _).comp (hv.tendsto_div_sSup hv_bdd)
  rw [hexp_sSup] at hlim_exp
  refine hlim_exp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply, v]
  rw [div_div]
  exact (rpow_eq_exp_log_div (hpos n hn) ((m : ℝ) * (n : ℝ))).symm

end OneDim

/-! ### 2. Bivariate rectangular superadditivity and supermultiplicativity -/

section TwoDimDefs

/-- A bivariate sequence $u : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ is *positive-index
rectangularly superadditive* if it is positive-index superadditive in each variable when the other
variable is at least $1$. -/
def PosRectSuperadditive (u : ℕ → ℕ → ℝ) : Prop :=
  (∀ m₁ m₂ n, 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ n → u m₁ n + u m₂ n ≤ u (m₁ + m₂) n) ∧
  (∀ m n₁ n₂, 1 ≤ m → 1 ≤ n₁ → 1 ≤ n₂ → u m n₁ + u m n₂ ≤ u m (n₁ + n₂))

/-- Definitional equality expanding `Subadditive.PosRectSuperadditive u`. -/
theorem posRectSuperadditive_def (u : ℕ → ℕ → ℝ) :
    PosRectSuperadditive u =
      ((∀ m₁ m₂ n, 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ n → u m₁ n + u m₂ n ≤ u (m₁ + m₂) n) ∧
       (∀ m n₁ n₂, 1 ≤ m → 1 ≤ n₁ → 1 ≤ n₂ → u m n₁ + u m n₂ ≤ u m (n₁ + n₂))) := rfl

/-- Unfolding equivalence for `Subadditive.PosRectSuperadditive u`. -/
@[simp, grind =] theorem posRectSuperadditive_iff {u : ℕ → ℕ → ℝ} :
    PosRectSuperadditive u ↔
      (∀ m₁ m₂ n, 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ n → u m₁ n + u m₂ n ≤ u (m₁ + m₂) n) ∧
      (∀ m n₁ n₂, 1 ≤ m → 1 ≤ n₁ → 1 ≤ n₂ → u m n₁ + u m n₂ ≤ u m (n₁ + n₂)) := Iff.rfl

/-- A bivariate sequence $f : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ is *positive-index
rectangularly supermultiplicative* if it is positive-index supermultiplicative in each variable
when the other variable is at least $1$. -/
def PosRectSupermultiplicative (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ m₁ m₂ n, 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ n → f m₁ n * f m₂ n ≤ f (m₁ + m₂) n) ∧
  (∀ m n₁ n₂, 1 ≤ m → 1 ≤ n₁ → 1 ≤ n₂ → f m n₁ * f m n₂ ≤ f m (n₁ + n₂))

/-- Definitional equality expanding `Subadditive.PosRectSupermultiplicative f`. -/
theorem posRectSupermultiplicative_def (f : ℕ → ℕ → ℝ) :
    PosRectSupermultiplicative f =
      ((∀ m₁ m₂ n, 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ n → f m₁ n * f m₂ n ≤ f (m₁ + m₂) n) ∧
       (∀ m n₁ n₂, 1 ≤ m → 1 ≤ n₁ → 1 ≤ n₂ → f m n₁ * f m n₂ ≤ f m (n₁ + n₂))) := rfl

/-- Unfolding equivalence for `Subadditive.PosRectSupermultiplicative f`. -/
@[simp, grind =] theorem posRectSupermultiplicative_iff {f : ℕ → ℕ → ℝ} :
    PosRectSupermultiplicative f ↔
      (∀ m₁ m₂ n, 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ n → f m₁ n * f m₂ n ≤ f (m₁ + m₂) n) ∧
      (∀ m n₁ n₂, 1 ≤ m → 1 ≤ n₁ → 1 ≤ n₂ → f m n₁ * f m n₂ ≤ f m (n₁ + n₂)) := Iff.rfl

/-- Taking logarithms converts positive-index rectangular supermultiplicativity (for positive
bivariate sequences) into positive-index rectangular superadditivity. -/
theorem PosRectSupermultiplicative.log_posRectSuperadditive {f : ℕ → ℕ → ℝ}
    (hf : PosRectSupermultiplicative f) (hpos : ∀ m n, 1 ≤ m → 1 ≤ n → 0 < f m n) :
    PosRectSuperadditive (fun m n ↦ Real.log (f m n)) := by
  refine ⟨fun m₁ m₂ n hm₁ hm₂ hn ↦ ?_, fun m n₁ n₂ hm hn₁ hn₂ ↦ ?_⟩
  · have h1 := hpos m₁ n hm₁ hn
    have h2 := hpos m₂ n hm₂ hn
    rw [← Real.log_mul h1.ne' h2.ne']
    exact Real.log_le_log (mul_pos h1 h2) (hf.1 m₁ m₂ n hm₁ hm₂ hn)
  · have h1 := hpos m n₁ hm hn₁
    have h2 := hpos m n₂ hm hn₂
    rw [← Real.log_mul h1.ne' h2.ne']
    exact Real.log_le_log (mul_pos h1 h2) (hf.2 m n₁ n₂ hm hn₁ hn₂)

/-- Positive integer multiple inequality in the first coordinate:
$k \cdot u(m, n) \le u(k m, n)$ for $1 \le k, m, n$. -/
theorem PosRectSuperadditive.apply_mul_left_ge {u : ℕ → ℕ → ℝ} (hu : PosRectSuperadditive u)
    {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (k : ℝ) * u m n ≤ u (k * m) n := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hjm : 1 ≤ j * m := Nat.mul_pos hj hm
    calc ((j + 1 : ℕ) : ℝ) * u m n = (j : ℝ) * u m n + u m n := by push_cast; ring
      _ ≤ u (j * m) n + u m n := by linarith
      _ ≤ u (j * m + m) n := hu.1 (j * m) m n hjm hm hn
      _ = u ((j + 1) * m) n := by rw [Nat.add_one_mul]

/-- Positive integer multiple inequality in the second coordinate:
$l \cdot u(m, n) \le u(m, l n)$ for $1 \le l, m, n$. -/
theorem PosRectSuperadditive.apply_mul_right_ge {u : ℕ → ℕ → ℝ} (hu : PosRectSuperadditive u)
    {l m n : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (l : ℝ) * u m n ≤ u m (l * n) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hjn : 1 ≤ j * n := Nat.mul_pos hj hn
    calc ((j + 1 : ℕ) : ℝ) * u m n = (j : ℝ) * u m n + u m n := by push_cast; ring
      _ ≤ u m (j * n) + u m n := by linarith
      _ ≤ u m (j * n + n) := hu.2 m (j * n) n hm hjn hn
      _ = u m ((j + 1) * n) := by rw [Nat.add_one_mul]

/-- Joint rectangular multiple inequality:
$(k l) \cdot u(m, n) \le u(k m, l n)$ for $1 \le k, l, m, n$. -/
theorem PosRectSuperadditive.apply_mul_ge {u : ℕ → ℕ → ℝ} (hu : PosRectSuperadditive u)
    {k l m n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((k : ℝ) * (l : ℝ)) * u m n ≤ u (k * m) (l * n) := by
  have hkm : 1 ≤ k * m := Nat.mul_pos hk hm
  calc ((k : ℝ) * (l : ℝ)) * u m n = (l : ℝ) * ((k : ℝ) * u m n) := by ring
    _ ≤ (l : ℝ) * u (k * m) n :=
      mul_le_mul_of_nonneg_left (hu.apply_mul_left_ge hk hm hn) (Nat.cast_nonneg l)
    _ ≤ u (k * m) (l * n) := hu.apply_mul_right_ge hl hkm hn

/-- Coordinatewise monotonicity of a nonnegative rectangularly superadditive sequence on positive
indices. -/
theorem PosRectSuperadditive.mono {u : ℕ → ℕ → ℝ} (hu : PosRectSuperadditive u)
    (hnonneg : ∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ u m n) {m m' n n' : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmm' : m ≤ m') (hnn' : n ≤ n') :
    u m n ≤ u m' n' := by
  have hstep1 : u m n ≤ u m' n := by
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact le_rfl
    · have hsub : 1 ≤ m' - m := Nat.sub_pos_of_lt hlt
      have hsum : m + (m' - m) = m' := Nat.add_sub_of_le hmm'
      have h0 : 0 ≤ u (m' - m) n := hnonneg (m' - m) n hsub hn
      have h1 := hu.1 m (m' - m) n hm hsub hn
      rw [hsum] at h1
      linarith
  have hstep2 : u m' n ≤ u m' n' := by
    rcases eq_or_lt_of_le hnn' with rfl | hlt
    · exact le_rfl
    · have hm' : 1 ≤ m' := hm.trans hmm'
      have hsub : 1 ≤ n' - n := Nat.sub_pos_of_lt hlt
      have hsum : n + (n' - n) = n' := Nat.add_sub_of_le hnn'
      have h0 : 0 ≤ u m' (n' - n) := hnonneg m' (n' - n) hm' hsub
      have h1 := hu.2 m' n (n' - n) hm' hn hsub
      rw [hsum] at h1
      linarith
  exact hstep1.trans hstep2

end TwoDimDefs

/-! ### 3. Two-dimensional rectangular Fekete convergence -/

section RectFekete

/-- Rectangular asymptotic supremum $\sup_{m, n \ge 1} u(m, n) / (m n)$ for an additive bivariate
sequence $u : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$. -/
noncomputable def rectSup (u : ℕ → ℕ → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))}

/-- Definitional equality expanding `Subadditive.rectSup u`. -/
theorem rectSup_def (u : ℕ → ℕ → ℝ) :
    rectSup u = sSup {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))} := rfl

/-- Fixed-width row supremum $\sup_{n \ge 1} u(m, n) / (m n)$ for an additive bivariate sequence
$u : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ at width $m$. -/
noncomputable def rowSup (u : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))}

/-- Definitional equality expanding `Subadditive.rowSup u m`. -/
theorem rowSup_def (u : ℕ → ℕ → ℝ) (m : ℕ) :
    rowSup u m = sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))} := rfl

/-- Rectangular growth constant $\sup_{m, n \ge 1} f(m, n)^{1/(m n)}$ for a multiplicative
bivariate sequence $f : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$. -/
noncomputable def rectGrowthConst (f : ℕ → ℕ → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)}

/-- Definitional equality expanding `Subadditive.rectGrowthConst f`. -/
theorem rectGrowthConst_def (f : ℕ → ℕ → ℝ) :
    rectGrowthConst f =
      sSup {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)} := rfl

/-- Fixed-width row growth constant $\sup_{n \ge 1} f(m, n)^{1/(m n)}$ for a multiplicative
bivariate sequence $f : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ at width $m$. -/
noncomputable def rowGrowthConst (f : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)}

/-- Definitional equality expanding `Subadditive.rowGrowthConst f m`. -/
theorem rowGrowthConst_def (f : ℕ → ℕ → ℝ) (m : ℕ) :
    rowGrowthConst f m =
      sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)} := rfl

private lemma rectSet_nonempty (u : ℕ → ℕ → ℝ) :
    {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))}.Nonempty :=
  ⟨u 1 1 / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)), 1, 1, le_rfl, le_rfl, rfl⟩

private lemma rectSet_bddAbove {u : ℕ → ℕ → ℝ} {C : ℝ}
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → u m n ≤ C * ((m : ℝ) * (n : ℝ))) :
    BddAbove {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))} := by
  refine ⟨C, ?_⟩
  rintro _ ⟨m, n, hm, hn, rfl⟩
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  exact (div_le_iff₀ hmn).mpr (hle m n hm hn)

private lemma rowSet_nonempty (u : ℕ → ℕ → ℝ) (m : ℕ) :
    {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))}.Nonempty :=
  ⟨u m 1 / ((m : ℝ) * ((1 : ℕ) : ℝ)), 1, le_rfl, rfl⟩

private lemma rowSet_bddAbove {u : ℕ → ℕ → ℝ} {C : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → u m n ≤ C * ((m : ℝ) * (n : ℝ))) :
    BddAbove {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))} := by
  refine ⟨C, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  exact (div_le_iff₀ hmn).mpr (hle m n hm hn)

/-- Bounds $0 \le \mathrm{rectSup}(u) \le C$ for a nonnegative sequence satisfying
$u(m, n) \le C m n$ for $m, n \ge 1$. -/
theorem PosRectSuperadditive.rectSup_bounds {u : ℕ → ℕ → ℝ} {C : ℝ}
    (hnonneg : ∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ u m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → u m n ≤ C * ((m : ℝ) * (n : ℝ))) :
    0 ≤ rectSup u ∧ rectSup u ≤ C := by
  have hbdd := rectSet_bddAbove hle
  have hne := rectSet_nonempty u
  refine ⟨?_, csSup_le hne ?_⟩
  · have h0 : (0 : ℝ) ≤ u 1 1 / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) := by
      simpa using hnonneg 1 1 le_rfl le_rfl
    exact h0.trans (le_csSup hbdd ⟨1, 1, le_rfl, le_rfl, rfl⟩)
  · rintro _ ⟨m, n, hm, hn, rfl⟩
    have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
    exact (div_le_iff₀ hmn).mpr (hle m n hm hn)

private lemma tendsto_natDiv_mul_div_self {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun M : ℕ ↦ ((M / k : ℕ) : ℝ) * (k : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun M : ℕ ↦ 1 - (k : ℝ) / (M : ℝ))
    (h := fun _ : ℕ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hdiv : (M : ℝ) < ((M / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by
      exact_mod_cast Nat.lt_div_mul_add hk
    rw [le_div_iff₀ hM_pos]
    have : (1 - (k : ℝ) / (M : ℝ)) * (M : ℝ) = (M : ℝ) - (k : ℝ) := by
      field_simp [hM_pos.ne']
    rw [this]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hle_div : ((M / k : ℕ) : ℝ) * (k : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self M k
    exact (div_le_one hM_pos).mpr hle_div

/-- Two-dimensional additive rectangular Fekete convergence: if $u : \mathbb{N} \to \mathbb{N} \to
\mathbb{R}$ is nonnegative, rectangularly superadditive, and satisfies $u(m, n) \le C m n$ for all
$m, n \ge 1$, then $u(m, n) / (m n) \to \mathrm{rectSup}(u)$ along `atTop ×ˢ atTop`. -/
theorem PosRectSuperadditive.tendsto_div_rectSup {u : ℕ → ℕ → ℝ} {C : ℝ}
    (hu : PosRectSuperadditive u)
    (hnonneg : ∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ u m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → u m n ≤ C * ((m : ℝ) * (n : ℝ))) :
    Tendsto (fun p : ℕ × ℕ ↦ u p.1 p.2 / ((p.1 : ℝ) * (p.2 : ℝ)))
      (atTop ×ˢ atTop) (𝓝 (rectSup u)) := by
  have hbdd := rectSet_bddAbove hle
  have hne := rectSet_nonempty u
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨m₀, n₀, hm₀, hn₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne ha
    set r := u m₀ n₀ / ((m₀ : ℝ) * (n₀ : ℝ))
    have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
    have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
    have hprod_tend :
        Tendsto (fun p : ℕ × ℕ ↦
          (((p.1 / m₀ : ℕ) : ℝ) * (m₀ : ℝ) / (p.1 : ℝ)) *
            (((p.2 / n₀ : ℕ) : ℝ) * (n₀ : ℝ) / (p.2 : ℝ)) * r)
          (atTop ×ˢ atTop) (𝓝 r) := by
      have h1 : Tendsto (fun p : ℕ × ℕ ↦ ((p.1 / m₀ : ℕ) : ℝ) * (m₀ : ℝ) / (p.1 : ℝ))
          (atTop ×ˢ atTop) (𝓝 1) := (tendsto_natDiv_mul_div_self hm₀).comp tendsto_fst
      have h2 : Tendsto (fun p : ℕ × ℕ ↦ ((p.2 / n₀ : ℕ) : ℝ) * (n₀ : ℝ) / (p.2 : ℝ))
          (atTop ×ˢ atTop) (𝓝 1) := (tendsto_natDiv_mul_div_self hn₀).comp tendsto_snd
      simpa using (h1.mul h2).mul_const r
    filter_upwards [hprod_tend.eventually (lt_mem_nhds hlt),
      (eventually_ge_atTop m₀).prod_mk (eventually_ge_atTop n₀)] with ⟨M, N⟩ hgt ⟨hM, hN⟩
    have hM_pos : 1 ≤ M := hm₀.trans hM
    have hN_pos : 1 ≤ N := hn₀.trans hN
    have hqM : 1 ≤ M / m₀ := Nat.div_pos hM hm₀
    have hqN : 1 ≤ N / n₀ := Nat.div_pos hN hn₀
    have h_u_ge : (((M / m₀ : ℕ) : ℝ) * ((N / n₀ : ℕ) : ℝ)) * u m₀ n₀ ≤ u M N :=
      (hu.apply_mul_ge hqM hqN hm₀ hn₀).trans (hu.mono hnonneg (Nat.mul_pos hqM hm₀)
        (Nat.mul_pos hqN hn₀) (Nat.div_mul_le_self M m₀) (Nat.div_mul_le_self N n₀))
    have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hM_pos) (Nat.cast_pos.mpr hN_pos)
    refine hgt.trans_le ?_
    have h_eq :
        (((M / m₀ : ℕ) : ℝ) * (m₀ : ℝ) / (M : ℝ)) *
          (((N / n₀ : ℕ) : ℝ) * (n₀ : ℝ) / (N : ℝ)) * r =
          (((M / m₀ : ℕ) : ℝ) * ((N / n₀ : ℕ) : ℝ)) * u m₀ n₀ / ((M : ℝ) * (N : ℝ)) := by
      dsimp only [r]
      field_simp [hm₀_pos.ne', hn₀_pos.ne', (Nat.cast_pos.mpr hM_pos).ne',
        (Nat.cast_pos.mpr hN_pos).ne']
    rw [h_eq]
    exact div_le_div_of_nonneg_right h_u_ge hMN_pos.le
  · filter_upwards [(eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ))]
      with ⟨M, N⟩ ⟨hM, hN⟩
    exact (le_csSup hbdd ⟨M, N, hM, hN, rfl⟩).trans_lt hb

/-- Fixed-width row Fekete convergence for an additive rectangularly superadditive sequence:
for $m \ge 1$, $u(m, n) / (m n) \to \mathrm{rowSup}(u, m)$ as $n \to \infty$. -/
theorem PosRectSuperadditive.tendsto_div_rowSup {u : ℕ → ℕ → ℝ} {C : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hu : PosRectSuperadditive u)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → u m n ≤ C * ((m : ℝ) * (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ u m n / ((m : ℝ) * (n : ℝ))) atTop (𝓝 (rowSup u m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let v : ℕ → ℝ := fun n ↦ u m n / (m : ℝ)
  have hv : PosSuperadditive v := fun n₁ n₂ hn₁ hn₂ ↦ by
    dsimp only [v]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hu.2 m n₁ n₂ hm hn₁ hn₂) hm_pos.le
  have hv_bdd : BddAbove ((fun n : ℕ ↦ v n / (n : ℝ)) '' Set.Ici 1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [v]
    rw [div_div]
    exact (div_le_iff₀ (mul_pos hm_pos hn_pos)).mpr (hle m n hm hn)
  have hlim := hv.tendsto_div_sSup hv_bdd
  have h_set_eq :
      (fun n : ℕ ↦ v n / (n : ℝ)) '' Set.Ici 1 =
        {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = u m n / ((m : ℝ) * (n : ℝ))} := by
    ext x
    simp only [mem_image, mem_Ici, Set.mem_ofPred_eq, v, div_div]
    exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hx.symm⟩, fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hx.symm⟩⟩
  rw [h_set_eq, ← rowSup_def] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [v]
  rw [div_div]

/-- Convergence of the fixed-width row suprema to the rectangular supremum:
$\mathrm{rowSup}(u, m) \to \mathrm{rectSup}(u)$ as $m \to \infty$. -/
theorem PosRectSuperadditive.tendsto_rowSup_rectSup {u : ℕ → ℕ → ℝ} {C : ℝ}
    (hu : PosRectSuperadditive u)
    (hnonneg : ∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ u m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → u m n ≤ C * ((m : ℝ) * (n : ℝ))) :
    Tendsto (fun m : ℕ ↦ rowSup u m) atTop (𝓝 (rectSup u)) := by
  have hbdd := rectSet_bddAbove hle
  have hlim := hu.tendsto_div_rectSup hnonneg hle
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hev := hlim.eventually (lt_mem_nhds ha)
    rw [Filter.Eventually, Filter.mem_prod_iff] at hev
    obtain ⟨S₁, hS₁, S₂, hS₂, hsub⟩ := hev
    obtain ⟨n, hnS₂, hn1⟩ := Filter.Eventually.exists (Filter.inter_mem hS₂ (eventually_ge_atTop 1))
    filter_upwards [hS₁, eventually_ge_atTop 1] with m hmS₁ hm1
    have hlt_mn : a < u m n / ((m : ℝ) * (n : ℝ)) := @hsub (m, n) ⟨hmS₁, hnS₂⟩
    exact hlt_mn.trans_le (le_csSup (rowSet_bddAbove hm1 hle) ⟨n, hn1, rfl⟩)
  · filter_upwards [eventually_ge_atTop 1] with m hm1
    exact (csSup_le (rowSet_nonempty u m) fun _ ⟨n, hn, h⟩ ↦
      h ▸ le_csSup hbdd ⟨m, n, hm1, hn, rfl⟩).trans_lt hb

private lemma pos_of_one_le_rect {f : ℕ → ℕ → ℝ}
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n) :
    ∀ m n, 1 ≤ m → 1 ≤ n → 0 < f m n :=
  fun m n hm hn ↦ lt_of_lt_of_le zero_lt_one (hge m n hm hn)

private lemma log_nonneg_of_one_le_rect {f : ℕ → ℕ → ℝ}
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n) :
    ∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ Real.log (f m n) :=
  fun m n hm hn ↦ Real.log_nonneg (hge m n hm hn)

private lemma log_le_mul_of_le_pow_rect {f : ℕ → ℕ → ℝ} {C : ℝ}
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ C ^ (m * n)) :
    ∀ m n, 1 ≤ m → 1 ≤ n → Real.log (f m n) ≤ Real.log C * ((m : ℝ) * (n : ℝ)) := by
  intro m n hm hn
  have h1 := Real.log_le_log (pos_of_one_le_rect hge m n hm hn) (hle m n hm hn)
  rw [Real.log_pow, Nat.cast_mul, mul_comm] at h1
  exact h1

/-- Multiplicative-additive identity relating `Subadditive.rectGrowthConst` to `Subadditive.rectSup`
of the logarithm. -/
theorem PosRectSupermultiplicative.rectGrowthConst_eq_exp_rectSup {f : ℕ → ℕ → ℝ} {C : ℝ}
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ C ^ (m * n)) :
    rectGrowthConst f = Real.exp (rectSup (fun m n ↦ Real.log (f m n))) := by
  have hpos := pos_of_one_le_rect hge
  have h_img :
      {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)} =
        Real.exp ''
          {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = Real.log (f m n) / ((m : ℝ) * (n : ℝ))} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨m, n, hm, hn, hy⟩ ↦ ⟨_, ⟨m, n, hm, hn, rfl⟩,
      (rpow_eq_exp_log_div (hpos m n hm hn) ((m : ℝ) * (n : ℝ))).symm.trans hy.symm⟩,
      fun ⟨_, ⟨m, n, hm, hn, rfl⟩, hy⟩ ↦ ⟨m, n, hm, hn,
        hy.symm.trans (rpow_eq_exp_log_div (hpos m n hm hn) ((m : ℝ) * (n : ℝ))).symm⟩⟩
  rw [rectGrowthConst_def, rectSup_def, h_img]
  exact (Real.exp_monotone.map_csSup_of_continuousAt Real.continuous_exp.continuousAt
    (rectSet_nonempty _) (rectSet_bddAbove (log_le_mul_of_le_pow_rect hge hle))).symm

/-- Multiplicative-additive identity relating `Subadditive.rowGrowthConst` to `Subadditive.rowSup`
of the logarithm for fixed width $m \ge 1$. -/
theorem PosRectSupermultiplicative.rowGrowthConst_eq_exp_rowSup {f : ℕ → ℕ → ℝ} {C : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ C ^ (m * n)) :
    rowGrowthConst f m = Real.exp (rowSup (fun m n ↦ Real.log (f m n)) m) := by
  have hpos := pos_of_one_le_rect hge
  have h_img :
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)} =
        Real.exp ''
          {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = Real.log (f m n) / ((m : ℝ) * (n : ℝ))} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨_, ⟨n, hn, rfl⟩,
      (rpow_eq_exp_log_div (hpos m n hm hn) ((m : ℝ) * (n : ℝ))).symm.trans hy.symm⟩,
      fun ⟨_, ⟨n, hn, rfl⟩, hy⟩ ↦ ⟨n, hn,
        hy.symm.trans (rpow_eq_exp_log_div (hpos m n hm hn) ((m : ℝ) * (n : ℝ))).symm⟩⟩
  rw [rowGrowthConst_def, rowSup_def, h_img]
  exact (Real.exp_monotone.map_csSup_of_continuousAt Real.continuous_exp.continuousAt
    (rowSet_nonempty _ m) (rowSet_bddAbove hm (log_le_mul_of_le_pow_rect hge hle))).symm

/-- Bounds $1 \le \mathrm{rectGrowthConst}(f) \le C$ for a sequence satisfying
$1 \le f(m, n) \le C^{m n}$ ($m, n \ge 1$, $1 \le C$). -/
theorem PosRectSupermultiplicative.rectGrowthConst_bounds {f : ℕ → ℕ → ℝ} {C : ℝ}
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ C ^ (m * n)) (hC : 1 ≤ C) :
    1 ≤ rectGrowthConst f ∧ rectGrowthConst f ≤ C := by
  have hbounds := PosRectSuperadditive.rectSup_bounds (log_nonneg_of_one_le_rect hge)
    (log_le_mul_of_le_pow_rect hge hle)
  rw [PosRectSupermultiplicative.rectGrowthConst_eq_exp_rectSup hge hle]
  refine ⟨Real.one_le_exp hbounds.1, ?_⟩
  calc Real.exp (rectSup fun m n ↦ Real.log (f m n))
      ≤ Real.exp (Real.log C) := Real.exp_le_exp.mpr hbounds.2
    _ = C := Real.exp_log (lt_of_lt_of_le zero_lt_one hC)

/-- Two-dimensional multiplicative rectangular Fekete convergence:
$f(m, n)^{1/(m n)} \to \mathrm{rectGrowthConst}(f)$ along `atTop ×ˢ atTop`. -/
theorem PosRectSupermultiplicative.tendsto_rpow_rectGrowthConst {f : ℕ → ℕ → ℝ} {C : ℝ}
    (hf : PosRectSupermultiplicative f)
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ C ^ (m * n)) :
    Tendsto (fun p : ℕ × ℕ ↦ (f p.1 p.2) ^ (((p.1 : ℝ) * (p.2 : ℝ))⁻¹))
      (atTop ×ˢ atTop) (𝓝 (rectGrowthConst f)) := by
  have hpos := pos_of_one_le_rect hge
  have hu := hf.log_posRectSuperadditive hpos
  have hlim := (Real.continuous_exp.tendsto _).comp
    (hu.tendsto_div_rectSup (log_nonneg_of_one_le_rect hge) (log_le_mul_of_le_pow_rect hge hle))
  rw [← PosRectSupermultiplicative.rectGrowthConst_eq_exp_rectSup hge hle] at hlim
  refine hlim.congr' ?_
  filter_upwards [(eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ))] with p hp
  exact (rpow_eq_exp_log_div (hpos p.1 p.2 hp.1 hp.2) ((p.1 : ℝ) * (p.2 : ℝ))).symm

/-- Fixed-width multiplicative row Fekete convergence: for $m \ge 1$,
$f(m, n)^{1/(m n)} \to \mathrm{rowGrowthConst}(f, m)$ as $n \to \infty$. -/
theorem PosRectSupermultiplicative.tendsto_rpow_rowGrowthConst {f : ℕ → ℕ → ℝ} {C : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hf : PosRectSupermultiplicative f)
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ C ^ (m * n)) :
    Tendsto (fun n : ℕ ↦ (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) atTop (𝓝 (rowGrowthConst f m)) := by
  have hpos := pos_of_one_le_rect hge
  have hu := hf.log_posRectSuperadditive hpos
  have hlim := (Real.continuous_exp.tendsto _).comp
    (hu.tendsto_div_rowSup hm (log_le_mul_of_le_pow_rect hge hle))
  rw [← PosRectSupermultiplicative.rowGrowthConst_eq_exp_rowSup hm hge hle] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  exact (rpow_eq_exp_log_div (hpos m n hm hn) ((m : ℝ) * (n : ℝ))).symm

/-- Convergence of the fixed-width row growth constants to the rectangular growth constant:
$\mathrm{rowGrowthConst}(f, m) \to \mathrm{rectGrowthConst}(f)$ as $m \to \infty$. -/
theorem PosRectSupermultiplicative.tendsto_rowGrowthConst_rectGrowthConst {f : ℕ → ℕ → ℝ} {C : ℝ}
    (hf : PosRectSupermultiplicative f)
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ C ^ (m * n)) :
    Tendsto (fun m : ℕ ↦ rowGrowthConst f m) atTop (𝓝 (rectGrowthConst f)) := by
  have hu := hf.log_posRectSuperadditive (pos_of_one_le_rect hge)
  have hlim := (Real.continuous_exp.tendsto _).comp
    (hu.tendsto_rowSup_rectSup (log_nonneg_of_one_le_rect hge) (log_le_mul_of_le_pow_rect hge hle))
  rw [← PosRectSupermultiplicative.rectGrowthConst_eq_exp_rectSup hge hle] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  exact (PosRectSupermultiplicative.rowGrowthConst_eq_exp_rowSup hm hge hle).symm

end RectFekete

/-! ### 4. Boundary-shift sandwich transfer lemmas -/

section Sandwich

private lemma tendsto_add_natCast_div_self (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
  have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (k : ℝ) / (n : ℝ)) atTop (𝓝 ((1 : ℝ) + 0)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds (x := (k : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop)
  rw [add_zero] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  push_cast
  field_simp [hn_pos.ne']

/-- Two-dimensional boundary-shift sandwich transfer: if $f(m, n)^{1/(m n)} \to L \ge 1$ along
`atTop ×ˢ atTop`, $1 \le f(m, n)$, and $f(m, n) \le g(m, n) \le f(m + k_1, n + k_2)$ for all
$m, n \ge 1$, then $g(m, n)^{1/(m n)} \to L$ along `atTop ×ˢ atTop`. -/
theorem tendsto_rpow_of_sandwich_rect {f g : ℕ → ℕ → ℝ} {k₁ k₂ : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hf : Tendsto (fun p : ℕ × ℕ ↦ (f p.1 p.2) ^ (((p.1 : ℝ) * (p.2 : ℝ))⁻¹))
      (atTop ×ˢ atTop) (𝓝 L))
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hsand : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ g m n ∧ g m n ≤ f (m + k₁) (n + k₂)) :
    Tendsto (fun p : ℕ × ℕ ↦ (g p.1 p.2) ^ (((p.1 : ℝ) * (p.2 : ℝ))⁻¹))
      (atTop ×ˢ atTop) (𝓝 L) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hshift_tend : Tendsto (fun p : ℕ × ℕ ↦ (p.1 + k₁, p.2 + k₂))
      (atTop ×ˢ atTop) (atTop ×ˢ atTop) :=
    (tendsto_add_atTop_nat k₁).prodMap (tendsto_add_atTop_nat k₂)
  have hf_shift :
      Tendsto (fun p : ℕ × ℕ ↦
        (f (p.1 + k₁) (p.2 + k₂)) ^ ((((p.1 + k₁ : ℕ) : ℝ) * ((p.2 + k₂ : ℕ) : ℝ))⁻¹))
        (atTop ×ˢ atTop) (𝓝 L) :=
    hf.comp hshift_tend
  have hratio :
      Tendsto (fun p : ℕ × ℕ ↦
        (((p.1 + k₁ : ℕ) : ℝ) * ((p.2 + k₂ : ℕ) : ℝ)) / ((p.1 : ℝ) * (p.2 : ℝ)))
        (atTop ×ˢ atTop) (𝓝 1) := by
    have h1 : Tendsto (fun p : ℕ × ℕ ↦ ((p.1 + k₁ : ℕ) : ℝ) / (p.1 : ℝ))
        (atTop ×ˢ atTop) (𝓝 1) :=
      (tendsto_add_natCast_div_self k₁).comp tendsto_fst
    have h2 : Tendsto (fun p : ℕ × ℕ ↦ ((p.2 + k₂ : ℕ) : ℝ) / (p.2 : ℝ))
        (atTop ×ˢ atTop) (𝓝 1) :=
      (tendsto_add_natCast_div_self k₂).comp tendsto_snd
    simpa [mul_div_mul_comm] using h1.mul h2
  have h_upper_tend :
      Tendsto (fun p : ℕ × ℕ ↦ (f (p.1 + k₁) (p.2 + k₂)) ^ (((p.1 : ℝ) * (p.2 : ℝ))⁻¹))
        (atTop ×ˢ atTop) (𝓝 L) := by
    have hpow :
        Tendsto (fun p : ℕ × ℕ ↦
          ((f (p.1 + k₁) (p.2 + k₂)) ^ ((((p.1 + k₁ : ℕ) : ℝ) * ((p.2 + k₂ : ℕ) : ℝ))⁻¹)) ^
            ((((p.1 + k₁ : ℕ) : ℝ) * ((p.2 + k₂ : ℕ) : ℝ)) / ((p.1 : ℝ) * (p.2 : ℝ))))
          (atTop ×ˢ atTop) (𝓝 (L ^ (1 : ℝ))) :=
      (Real.continuousAt_rpow (L, 1) (Or.inl hL_pos.ne')).tendsto.comp (hf_shift.prodMk_nhds hratio)
    rw [Real.rpow_one] at hpow
    refine hpow.congr' ?_
    filter_upwards [(eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ))] with p hp
    have h1 : 1 ≤ p.1 + k₁ := le_add_right hp.1
    have h2 : 1 ≤ p.2 + k₂ := le_add_right hp.2
    have hf_nonneg : 0 ≤ f (p.1 + k₁) (p.2 + k₂) := by linarith [hge (p.1 + k₁) (p.2 + k₂) h1 h2]
    have hd_pos : (0 : ℝ) < ((p.1 + k₁ : ℕ) : ℝ) * ((p.2 + k₂ : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)
    rw [← Real.rpow_mul hf_nonneg]
    congr 1
    field_simp [hd_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf h_upper_tend ?_ ?_
  · filter_upwards [(eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ))] with p hp
    exact Real.rpow_le_rpow (by linarith [hge p.1 p.2 hp.1 hp.2]) (hsand p.1 p.2 hp.1 hp.2).1
      (by positivity)
  · filter_upwards [(eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ))] with p hp
    have hg_nonneg : 0 ≤ g p.1 p.2 := by
      linarith [hge p.1 p.2 hp.1 hp.2, (hsand p.1 p.2 hp.1 hp.2).1]
    exact Real.rpow_le_rpow hg_nonneg (hsand p.1 p.2 hp.1 hp.2).2 (by positivity)

/-- Fixed-width one-dimensional boundary-shift sandwich transfer: for fixed $m \ge 1$, if
$h_1(n)^{1/(m n)} \to L \ge 1$, $1 \le h_1(n)$, and $h_1(n) \le h_2(n) \le h_1(n + k)$ for all
$n \ge 1$, then $h_2(n)^{1/(m n)} \to L$ as $n \to \infty$. -/
theorem tendsto_rpow_of_sandwich_row {m k : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 1 ≤ L)
    {h₁ h₂ : ℕ → ℝ}
    (hh₁ : Tendsto (fun n : ℕ ↦ (h₁ n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) atTop (𝓝 L))
    (hge : ∀ n, 1 ≤ n → 1 ≤ h₁ n)
    (hsand : ∀ n, 1 ≤ n → h₁ n ≤ h₂ n ∧ h₂ n ≤ h₁ (n + k)) :
    Tendsto (fun n : ℕ ↦ (h₂ n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) atTop (𝓝 L) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh₁_shift :
      Tendsto (fun n : ℕ ↦ (h₁ (n + k)) ^ (((m : ℝ) * ((n + k : ℕ) : ℝ))⁻¹)) atTop (𝓝 L) :=
    hh₁.comp (tendsto_add_atTop_nat k)
  have hratio : Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    tendsto_add_natCast_div_self k
  have h_upper_tend :
      Tendsto (fun n : ℕ ↦ (h₁ (n + k)) ^ (((m : ℝ) * (n : ℝ))⁻¹)) atTop (𝓝 L) := by
    have hpow :
        Tendsto (fun n : ℕ ↦
          ((h₁ (n + k)) ^ (((m : ℝ) * ((n + k : ℕ) : ℝ))⁻¹)) ^ (((n + k : ℕ) : ℝ) / (n : ℝ)))
          atTop (𝓝 (L ^ (1 : ℝ))) :=
      (Real.continuousAt_rpow (L, 1) (Or.inl hL_pos.ne')).tendsto.comp
        (hh₁_shift.prodMk_nhds hratio)
    rw [Real.rpow_one] at hpow
    refine hpow.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hnk : 1 ≤ n + k := le_add_right hn
    have h_nonneg : 0 ≤ h₁ (n + k) := by linarith [hge (n + k) hnk]
    have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk
    rw [← Real.rpow_mul h_nonneg]
    congr 1
    field_simp [hm_pos.ne', hnk_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh₁ h_upper_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_rpow (by linarith [hge n hn]) (hsand n hn).1 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h2_nonneg : 0 ≤ h₂ n := by linarith [hge n hn, (hsand n hn).1]
    exact Real.rpow_le_rpow h2_nonneg (hsand n hn).2 (by positivity)

/-- Fixed-width row-limit sandwich transfer: if $f$ is rectangularly supermultiplicative with
$1 \le f(m, n) \le C^{m n}$ ($1 \le C$), $g$ is sandwiched by $f(m, n) \le g(m, n) \le
f(m + k, n)$ for all $m, n \ge 1$, and $g(m, n)^{1/(m n)} \to L_m$ for every $m \ge 1$, then
$L_m \to \mathrm{rectGrowthConst}(f)$ as $m \to \infty$. -/
theorem tendsto_rowLimit_of_sandwich {f g : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {C : ℝ} {k : ℕ}
    (hf : PosRectSupermultiplicative f)
    (hge : ∀ m n, 1 ≤ m → 1 ≤ n → 1 ≤ f m n)
    (hle : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ C ^ (m * n)) (hC : 1 ≤ C)
    (hsand : ∀ m n, 1 ≤ m → 1 ≤ n → f m n ≤ g m n ∧ g m n ≤ f (m + k) n)
    (hg_lim : ∀ m, 1 ≤ m →
      Tendsto (fun n : ℕ ↦ (g m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) atTop (𝓝 (L m))) :
    Tendsto L atTop (𝓝 (rectGrowthConst f)) := by
  have hrow_tend := hf.tendsto_rowGrowthConst_rectGrowthConst hge hle
  have h_bounds := PosRectSupermultiplicative.rectGrowthConst_bounds hge hle hC
  have hrect_pos : 0 < rectGrowthConst f := lt_of_lt_of_le zero_lt_one h_bounds.1
  have h_upper_tend :
      Tendsto (fun m : ℕ ↦ (rowGrowthConst f (m + k)) ^ (((m + k : ℕ) : ℝ) / (m : ℝ)))
        atTop (𝓝 (rectGrowthConst f)) := by
    have hshift := hrow_tend.comp (tendsto_add_atTop_nat k)
    have hratio := tendsto_add_natCast_div_self k
    have hpow :=
      (Real.continuousAt_rpow (rectGrowthConst f, 1) (Or.inl hrect_pos.ne')).tendsto.comp
        (hshift.prodMk_nhds hratio)
    simpa [Function.comp_def, Real.rpow_one] using hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrow_tend h_upper_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hf_lim := hf.tendsto_rpow_rowGrowthConst hm hge hle
    refine le_of_tendsto_of_tendsto hf_lim (hg_lim m hm) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_rpow (by linarith [hge m n hm hn]) (hsand m n hm hn).1 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hmk : 1 ≤ m + k := le_add_right hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr hmk
    have hf_mk_lim := hf.tendsto_rpow_rowGrowthConst hmk hge hle
    have h_rhs_lim :
        Tendsto (fun n : ℕ ↦ (f (m + k) n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) atTop
          (𝓝 ((rowGrowthConst f (m + k)) ^ (((m + k : ℕ) : ℝ) / (m : ℝ)))) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (((m + k : ℕ) : ℝ) / (m : ℝ)))
          (rowGrowthConst f (m + k)) :=
        Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
      have hpow := hcont.tendsto.comp hf_mk_lim
      refine hpow.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      dsimp only [Function.comp_apply]
      have hf_nonneg : 0 ≤ f (m + k) n := by linarith [hge (m + k) n hmk hn]
      rw [← Real.rpow_mul hf_nonneg]
      congr 1
      field_simp [hm_pos.ne', hmk_pos.ne']
    refine le_of_tendsto_of_tendsto (hg_lim m hm) h_rhs_lim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hg_nonneg : 0 ≤ g m n := by linarith [hge m n hm hn, (hsand m n hm hn).1]
    exact Real.rpow_le_rpow hg_nonneg (hsand m n hm hn).2 (by positivity)

end Sandwich

/-! ### 5. Positive and negative separation witnesses -/

section Witnesses

/-- Positive witness: the exponential area function $(m, n) \mapsto 2^{m n}$ is positive-index
rectangularly supermultiplicative. -/
theorem posRectSupermultiplicative_two_pow_mul :
    PosRectSupermultiplicative (fun m n : ℕ ↦ (2 : ℝ) ^ (m * n)) := by
  refine ⟨fun m₁ m₂ n _ _ _ ↦ ?_, fun m n₁ n₂ _ _ _ ↦ ?_⟩
  · dsimp only
    rw [← pow_add, add_mul]
  · dsimp only
    rw [← pow_add, mul_add]

/-- The rectangular growth constant of $(m, n) \mapsto 2^{m n}$ equals $2$. -/
theorem rectGrowthConst_two_pow_mul :
    rectGrowthConst (fun m n : ℕ ↦ (2 : ℝ) ^ (m * n)) = 2 := by
  have hval : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ((2 : ℝ) ^ (m * n)) ^ (((m : ℝ) * (n : ℝ))⁻¹) = 2 := fun m n hm hn ↦ by
    have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul,
      mul_inv_cancel₀ hmn_pos.ne', Real.rpow_one]
  have h_set :
      {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
          x = ((2 : ℝ) ^ (m * n)) ^ (((m : ℝ) * (n : ℝ))⁻¹)} = {(2 : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨m, n, hm, hn, rfl⟩
      exact hval m n hm hn
    · rintro rfl
      exact ⟨1, 1, le_rfl, le_rfl, (hval 1 1 le_rfl le_rfl).symm⟩
  rw [rectGrowthConst_def, h_set, csSup_singleton]

/-- Negative witness: the perimeter-type function $(m, n) \mapsto 2^{m + n}$ is not positive-index
rectangularly supermultiplicative, since $2^{1 + 1} \cdot 2^{1 + 1} = 16 > 8 = 2^{(1 + 1) + 1}$. -/
theorem not_posRectSupermultiplicative_two_pow_add :
    ¬ PosRectSupermultiplicative (fun m n : ℕ ↦ (2 : ℝ) ^ (m + n)) := by
  intro h
  have h1 := h.1 1 1 1 le_rfl le_rfl le_rfl
  norm_num at h1
end Witnesses
end Subadditive
