module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Elliptic and Parabolic Viscosity Semijets

This file defines second-order elliptic and parabolic superjets, subjets, and their closures
in `EuclideanSpace ℝ ι`, together with basic structural properties, neighborhood invariance,
and single-time specializations.

## References

* Crandall, M. G., Ishii, H., and Lions, P.-L., *User's guide to viscosity solutions of
  second order partial differential equations*, Bull. Amer. Math. Soc. (N.S.) 27 (1992), 1–67.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter Matrix Metric Set

open scoped RealInnerProductSpace Topology

section EllipticSemijet

variable {ι : Type*} [Fintype ι]

/-- Second-order elliptic superjet `J^{2,+}_{Ω} u(x₀)` on `EuclideanSpace ℝ ι`. -/
def ellipticSuperjet (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | pX.2.IsSymm ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
      u x ≤ u x₀ + ⟪pX.1, x - x₀⟫ +
        (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (pX.2 *ᵥ (x - x₀).ofLp)) + ε * ‖x - x₀‖ ^ 2}

theorem mem_ellipticSuperjet_iff {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjet Ω u x₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
          u x ≤ u x₀ + ⟪p, x - x₀⟫ +
            (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) + ε * ‖x - x₀‖ ^ 2 :=
  Iff.rfl

theorem isSymm_of_mem_ellipticSuperjet {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSuperjet Ω u x₀) : X.IsSymm :=
  h.1

/-- Second-order elliptic subjet `J^{2,-}_{Ω} u(x₀)` defined by negation symmetry. -/
def ellipticSubjet (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | (-pX.1, -pX.2) ∈ ellipticSuperjet Ω (-u) x₀}

theorem mem_ellipticSubjet_iff_neg {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔ (-p, -X) ∈ ellipticSuperjet Ω (-u) x₀ :=
  Iff.rfl

theorem isSymm_of_mem_ellipticSubjet {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSubjet Ω u x₀) : X.IsSymm := by
  have h1 : (-X)ᵀ = -X := h.1
  rw [Matrix.transpose_neg, neg_inj] at h1
  exact h1

/-- Sequential closure of the second-order elliptic superjet `\bar{J}^{2,+}_{Ω} u(x₀)`. -/
def ellipticSuperjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | pX.2.IsSymm ∧
    ∃ (x : ℕ → EuclideanSpace ℝ ι) (p : ℕ → EuclideanSpace ℝ ι) (X : ℕ → Matrix ι ι ℝ),
      (∀ n, x n ∈ Ω) ∧ (∀ n, (p n, X n) ∈ ellipticSuperjet Ω u (x n)) ∧
      Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
      Tendsto p atTop (𝓝 pX.1) ∧ Tendsto X atTop (𝓝 pX.2)}

theorem mem_ellipticSuperjetClosure_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (pSeq : ℕ → EuclideanSpace ℝ ι)
          (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, (pSeq n, XSeq n) ∈ ellipticSuperjet Ω u (x n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
          Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) :=
  Iff.rfl

theorem isSymm_of_mem_ellipticSuperjetClosure {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSuperjetClosure Ω u x₀) : X.IsSymm :=
  h.1

/-- Sequential closure of the second-order elliptic subjet `\bar{J}^{2,-}_{Ω} u(x₀)`. -/
def ellipticSubjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | (-pX.1, -pX.2) ∈ ellipticSuperjetClosure Ω (-u) x₀}

theorem mem_ellipticSubjetClosure_iff_neg {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔ (-p, -X) ∈ ellipticSuperjetClosure Ω (-u) x₀ :=
  Iff.rfl

theorem mem_ellipticSubjetClosure_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (pSeq : ℕ → EuclideanSpace ℝ ι)
          (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, (pSeq n, XSeq n) ∈ ellipticSubjet Ω u (x n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
          Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  rw [mem_ellipticSubjetClosure_iff_neg, mem_ellipticSuperjetClosure_iff]
  constructor
  · rintro ⟨hSymm, x, pSeq, XSeq, hxΩ, hjet, hx, hu, hp, hX⟩
    have hSymm' : X.IsSymm := by
      have h1 : (-X)ᵀ = -X := hSymm
      rw [Matrix.transpose_neg, neg_inj] at h1
      exact h1
    refine ⟨hSymm', x, (fun n ↦ -pSeq n), (fun n ↦ -XSeq n), hxΩ, ?_, hx, ?_, ?_, ?_⟩
    · intro n
      rw [mem_ellipticSubjet_iff_neg, neg_neg, neg_neg]
      exact hjet n
    · simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using hu.neg
    · simpa only [neg_neg] using hp.neg
    · simpa only [neg_neg] using hX.neg
  · rintro ⟨hSymm, x, pSeq, XSeq, hxΩ, hjet, hx, hu, hp, hX⟩
    have hSymm' : (-X).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_neg, hSymm]
    refine ⟨hSymm', x, (fun n ↦ -pSeq n), (fun n ↦ -XSeq n), hxΩ, ?_, hx, hu.neg, hp.neg, hX.neg⟩
    intro n
    exact mem_ellipticSubjet_iff_neg.mp (hjet n)

theorem ellipticSuperjet_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hEq : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r) :
    ellipticSuperjet Ω u x₀ = ellipticSuperjet Ω' u x₀ := by
  suffices hsub : ∀ {A B : Set (EuclideanSpace ℝ ι)},
      A ∩ Metric.ball x₀ r = B ∩ Metric.ball x₀ r →
      ellipticSuperjet A u x₀ ⊆ ellipticSuperjet B u x₀ from
    Subset.antisymm (hsub hEq) (hsub hEq.symm)
  intro A B hAB
  rintro ⟨p, X⟩ h
  rw [mem_ellipticSuperjet_iff] at h ⊢
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := h.2 ε hε
  refine ⟨min δ r, lt_min hδ hr, fun x hxB hx_norm ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hx_norm (min_le_right δ r)
  have hxA : x ∈ A := by
    have hx_inter : x ∈ A ∩ Metric.ball x₀ r := by
      rw [hAB]
      exact ⟨hxB, hx_ball⟩
    exact hx_inter.1
  exact hbound x hxA (lt_of_lt_of_le hx_norm (min_le_left δ r))

theorem mem_ellipticSuperjetClosure_of_mem {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hx₀ : x₀ ∈ Ω) (h : (p, X) ∈ ellipticSuperjet Ω u x₀) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ := by
  rw [mem_ellipticSuperjetClosure_iff]
  exact ⟨isSymm_of_mem_ellipticSuperjet h, fun _ ↦ x₀, fun _ ↦ p, fun _ ↦ X,
    fun _ ↦ hx₀, fun _ ↦ h, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds⟩

theorem mem_ellipticSuperjetClosure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ ι} {pSeq : ℕ → EuclideanSpace ℝ ι}
    {XSeq : ℕ → Matrix ι ι ℝ}
    (hjet : ∀ k, (pSeq k, XSeq k) ∈ ellipticSuperjetClosure Ω u (xSeq k))
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (hu : Tendsto (u ∘ xSeq) atTop (𝓝 (u x₀)))
    (hp : Tendsto pSeq atTop (𝓝 p)) (hX : Tendsto XSeq atTop (𝓝 X)) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ := by
  rw [mem_ellipticSuperjetClosure_iff]
  have hXsymm : X.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    have hXij : Tendsto (fun k ↦ XSeq k i j) atTop (𝓝 (X i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) i)) j
    have hXji : Tendsto (fun k ↦ XSeq k j i) atTop (𝓝 (X j i)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) j)) i
    have heq : (fun k ↦ XSeq k j i) = fun k ↦ XSeq k i j :=
      funext fun k ↦ congr_fun (congr_fun (hjet k).1 i) j
    exact tendsto_nhds_unique (heq ▸ hXji) hXij
  have hchoice : ∀ k : ℕ, ∃ (y : EuclideanSpace ℝ ι) (q : EuclideanSpace ℝ ι) (Y : Matrix ι ι ℝ),
      y ∈ Ω ∧ (q, Y) ∈ ellipticSuperjet Ω u y ∧
      ‖y - xSeq k‖ < 1 / ((k : ℝ) + 1) ∧
      |u y - u (xSeq k)| < 1 / ((k : ℝ) + 1) ∧
      ‖q - pSeq k‖ < 1 / ((k : ℝ) + 1) ∧
      ∀ i j, |Y i j - XSeq k i j| < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, x_k, p_k, X_k, hxΩ_k, hjet_k, hx_k, hu_k, hp_k, hX_k⟩ :=
      mem_ellipticSuperjetClosure_iff.mp (hjet k)
    have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have ev1 : ∀ᶠ m in atTop, ‖x_k m - xSeq k‖ < 1 / ((k : ℝ) + 1) := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hx_k) _ hεk
    have ev2 : ∀ᶠ m in atTop, |u (x_k m) - u (xSeq k)| < 1 / ((k : ℝ) + 1) := by
      simpa only [Function.comp_apply, Real.dist_eq] using (Metric.tendsto_nhds.mp hu_k) _ hεk
    have ev3 : ∀ᶠ m in atTop, ‖p_k m - pSeq k‖ < 1 / ((k : ℝ) + 1) := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hp_k) _ hεk
    have ev4 : ∀ᶠ m in atTop, ∀ i j, |X_k m i j - XSeq k i j| < 1 / ((k : ℝ) + 1) :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ by
        simpa only [Real.dist_eq] using
          (Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX_k) i)) j)) _ hεk
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ := (ev1.and (ev2.and (ev3.and ev4))).exists
    exact ⟨x_k m, p_k m, X_k m, hxΩ_k m, hjet_k m, hm1, hm2, hm3, hm4⟩
  choose y q Y hyΩ hqY hy_dist hu_dist hq_dist hY_dist using hchoice
  have hy : Tendsto y atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := (Metric.tendsto_nhds.mp hx) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    linarith [dist_triangle (y k) (xSeq k) x₀, dist_eq_norm (y k) (xSeq k), hy_dist k]
  have huy : Tendsto (u ∘ y) atTop (𝓝 (u x₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := (Metric.tendsto_nhds.mp hu) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    have h1 : dist (u (y k)) (u (xSeq k)) < 1 / ((k : ℝ) + 1) := by
      rw [Real.dist_eq]
      exact hu_dist k
    have h2 : dist (u (xSeq k)) (u x₀) < ε / 2 := hk'
    dsimp only [Function.comp_apply]
    linarith [dist_triangle (u (y k)) (u (xSeq k)) (u x₀)]
  have hq : Tendsto q atTop (𝓝 p) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := (Metric.tendsto_nhds.mp hp) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    linarith [dist_triangle (q k) (pSeq k) p, dist_eq_norm (q k) (pSeq k), hq_dist k]
  have hY : Tendsto Y atTop (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := (Metric.tendsto_nhds.mp
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) i)) j)) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    have h1 : dist (Y k i j) (XSeq k i j) < 1 / ((k : ℝ) + 1) := by
      rw [Real.dist_eq]
      exact hY_dist k i j
    linarith [dist_triangle (Y k i j) (XSeq k i j) (X i j)]
  exact ⟨hXsymm, y, q, Y, hyΩ, hqY, hy, huy, hq, hY⟩

end EllipticSemijet

section MultiTimeParabolicSemijet

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Multi-time parabolic superjet `P^{2,+}_{Ω, S} u(x₀, t₀)` with backward-in-time
approximation in each time coordinate. -/
def parabolicSuperjet (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    Set ((κ → ℝ) × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | apX.2.2.IsSymm ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
      ‖x - x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
        u x t ≤ u x₀ t₀ + (∑ i, apX.1 i * (t i - t₀ i)) + ⟪apX.2.1, x - x₀⟫ +
          (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (apX.2.2 *ᵥ (x - x₀).ofLp)) +
          ε * ((∑ i, (t₀ i - t i)) + ‖x - x₀‖ ^ 2)}

/-- Sequential closure of the multi-time parabolic superjet `\bar{P}^{2,+}_{Ω, S} u(x₀, t₀)`. -/
def parabolicSuperjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    Set ((κ → ℝ) × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | apX.2.2.IsSymm ∧
    ∃ (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ → κ → ℝ)
      (a : ℕ → κ → ℝ) (p : ℕ → EuclideanSpace ℝ ι) (X : ℕ → Matrix ι ι ℝ),
      (∀ n, x n ∈ Ω) ∧ (∀ n, t n ∈ S) ∧ (∀ n i, t n i ≤ t₀ i) ∧
      (∀ n, (a n, p n, X n) ∈ parabolicSuperjet Ω S u (x n) (t n)) ∧
      Tendsto x atTop (𝓝 x₀) ∧ Tendsto t atTop (𝓝 t₀) ∧
      Tendsto (fun n ↦ u (x n) (t n)) atTop (𝓝 (u x₀ t₀)) ∧
      Tendsto a atTop (𝓝 apX.1) ∧ Tendsto p atTop (𝓝 apX.2.1) ∧ Tendsto X atTop (𝓝 apX.2.2)}

end MultiTimeParabolicSemijet

section SingleTimeParabolicSemijet

variable {ι : Type*} [Fintype ι]

/-- Single-time parabolic superjet `P^{2,+}_{Ω, I} u(x₀, t₀)`. -/
def parabolicSuperjet1 (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (fun _ : Fin 1 ↦ apX.1, apX.2.1, apX.2.2) ∈
    parabolicSuperjet Ω {t : Fin 1 → ℝ | t 0 ∈ I} (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀)}

theorem mem_parabolicSuperjet1_iff {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ I, t ≤ t₀ → ‖x - x₀‖ < δ → t₀ - t < δ →
          u x t ≤ u x₀ t₀ + a * (t - t₀) + ⟪p, x - x₀⟫ +
            (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) +
            ε * ((t₀ - t) + ‖x - x₀‖ ^ 2) := by
  change (X.IsSymm ∧ _) ↔ _
  constructor
  · rintro ⟨hSymm, h⟩
    refine ⟨hSymm, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, fun x hxΩ t htI htle hxδ htδ ↦ ?_⟩
    have htδ' : (∑ _ : Fin 1, (t₀ - t)) < δ := by
      simpa only [Fin.sum_univ_one] using htδ
    have hineq := hbound x hxΩ (fun _ ↦ t) htI (fun _ ↦ htle) hxδ htδ'
    simpa only [Fin.sum_univ_one] using hineq
  · rintro ⟨hSymm, h⟩
    refine ⟨hSymm, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, fun x hxΩ t htI htle hxδ htδ ↦ ?_⟩
    rw [Fin.sum_univ_one] at htδ
    have hineq := hbound x hxΩ (t 0) htI (htle 0) hxδ htδ
    simpa only [Fin.sum_univ_one] using hineq

/-- Single-time parabolic subjet `P^{2,-}_{Ω, I} u(x₀, t₀)`. -/
def parabolicSubjet1 (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet1 Ω I (fun x t ↦ -u x t) x₀ t₀}

theorem mem_parabolicSubjet1_iff_neg {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (-a, -p, -X) ∈ parabolicSuperjet1 Ω I (fun x t ↦ -u x t) x₀ t₀ :=
  Iff.rfl

/-- Closure of the single-time parabolic superjet `\bar{P}^{2,+}_{Ω, I} u(x₀, t₀)`. -/
def parabolicSuperjet1Closure (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (fun _ : Fin 1 ↦ apX.1, apX.2.1, apX.2.2) ∈
    parabolicSuperjetClosure Ω {t : Fin 1 → ℝ | t 0 ∈ I} (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀)}

@[grind =]
theorem mem_parabolicSuperjet1Closure_iff {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ → ℝ)
          (aSeq : ℕ → ℝ) (pSeq : ℕ → EuclideanSpace ℝ ι) (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, t n ∈ I) ∧ (∀ n, t n ≤ t₀) ∧
          (∀ n, (aSeq n, pSeq n, XSeq n) ∈ parabolicSuperjet1 Ω I u (x n) (t n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto t atTop (𝓝 t₀) ∧
          Tendsto (fun n ↦ u (x n) (t n)) atTop (𝓝 (u x₀ t₀)) ∧
          Tendsto aSeq atTop (𝓝 a) ∧ Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  change (X.IsSymm ∧ _) ↔ _
  constructor
  · rintro ⟨hSymm, x, tFin, aFin, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hX⟩
    refine ⟨hSymm, x, (fun n ↦ tFin n 0), (fun n ↦ aFin n 0), pSeq, XSeq,
      hxΩ, htI, fun n ↦ htle n 0, ?_, hx, (tendsto_pi_nhds.mp ht) 0, hu,
      (tendsto_pi_nhds.mp ha) 0, hp, hX⟩
    intro n
    have ht_eq : (fun _ : Fin 1 ↦ tFin n 0) = tFin n :=
      funext fun i ↦ congrArg (tFin n) (Subsingleton.elim 0 i)
    have ha_eq : (fun _ : Fin 1 ↦ aFin n 0) = aFin n :=
      funext fun i ↦ congrArg (aFin n) (Subsingleton.elim 0 i)
    change (fun _ : Fin 1 ↦ aFin n 0, pSeq n, XSeq n) ∈
      parabolicSuperjet Ω {t : Fin 1 → ℝ | t 0 ∈ I} (fun x t ↦ u x (t 0)) (x n)
        (fun _ ↦ tFin n 0)
    rw [ht_eq, ha_eq]
    exact hjet n
  · rintro ⟨hSymm, x, t, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hX⟩
    exact ⟨hSymm, x, (fun n _ ↦ t n), (fun n _ ↦ aSeq n), pSeq, XSeq,
      hxΩ, htI, fun n _ ↦ htle n, hjet, hx, tendsto_pi_nhds.mpr fun _ ↦ ht, hu,
      tendsto_pi_nhds.mpr fun _ ↦ ha, hp, hX⟩

/-- Closure of the single-time parabolic subjet `\bar{P}^{2,-}_{Ω, I} u(x₀, t₀)`. -/
def parabolicSubjet1Closure (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet1Closure Ω I (fun x t ↦ -u x t) x₀ t₀}

theorem mem_parabolicSubjet1Closure_iff_neg {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      (-a, -p, -X) ∈ parabolicSuperjet1Closure Ω I (fun x t ↦ -u x t) x₀ t₀ :=
  Iff.rfl

theorem mem_ellipticSuperjet_of_mem_parabolicSuperjet1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} (ht₀ : t₀ ∈ I) (h : (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀) :
    (p, X) ∈ ellipticSuperjet Ω (fun x ↦ u x t₀) x₀ := by
  rw [mem_parabolicSuperjet1_iff] at h
  rw [mem_ellipticSuperjet_iff]
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := h.2 ε hε
  refine ⟨δ, hδ, fun x hxΩ hxδ ↦ ?_⟩
  have h0 : t₀ - t₀ < δ := by simpa only [sub_self] using hδ
  have hineq := hbound x hxΩ t₀ ht₀ le_rfl hxδ h0
  rw [sub_self, mul_zero] at hineq
  linarith

theorem parabolicSuperjet1_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} {I I' : Set ℝ}
    (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) (u : EuclideanSpace ℝ ι → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1 Ω I u x₀ t₀ ⊆ parabolicSuperjet1 Ω' I' u x₀ t₀ := by
  rintro ⟨a, p, X⟩ h
  rw [mem_parabolicSuperjet1_iff] at h ⊢
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun x hx t ht ↦ hbound x (hΩ hx) t (hI ht)⟩

theorem mem_parabolicSuperjet1Closure_of_mem {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}
    (hx₀ : x₀ ∈ Ω) (ht₀ : t₀ ∈ I) (h : (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ := by
  rw [mem_parabolicSuperjet1Closure_iff]
  exact ⟨(mem_parabolicSuperjet1_iff.mp h).1, fun _ ↦ x₀, fun _ ↦ t₀, fun _ ↦ a, fun _ ↦ p,
    fun _ ↦ X, fun _ ↦ hx₀, fun _ ↦ ht₀, fun _ ↦ le_rfl, fun _ ↦ h, tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_const_nhds⟩

@[simp]
theorem parabolicSuperjet1_add_const (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1 Ω I (fun x t ↦ u x t + c) x₀ t₀ = parabolicSuperjet1 Ω I u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSuperjet1_iff]
  constructor
  · rintro ⟨hSymm, h⟩
    refine ⟨hSymm, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx t ht htle hxδ htδ ↦ by linarith [hbound x hx t ht htle hxδ htδ]⟩
  · rintro ⟨hSymm, h⟩
    refine ⟨hSymm, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx t ht htle hxδ htδ ↦ by linarith [hbound x hx t ht htle hxδ htδ]⟩

end SingleTimeParabolicSemijet

section SemijetWitnesses

theorem exists_mem_and_not_mem_parabolicSemijets1_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := 0
    (∃ apX, apX ∈ parabolicSuperjet1 Set.univ Set.univ (fun _ _ ↦ (0 : ℝ)) e₀ 0 ∧
      apX ∈ parabolicSubjet1 Set.univ Set.univ (fun _ _ ↦ (0 : ℝ)) e₀ 0) ∧
    (∃ a p X, (a, p, X) ∉ parabolicSuperjet1 Set.univ Set.univ (fun _ _ ↦ (0 : ℝ)) e₀ 0 ∧
      (-a, -p, -X) ∉ parabolicSubjet1 Set.univ Set.univ (fun _ _ ↦ (0 : ℝ)) e₀ 0) := by
  intro e₀
  refine ⟨⟨(0, 0, 0), ?_, ?_⟩, ⟨1, 0, 0, ?_, ?_⟩⟩
  · rw [mem_parabolicSuperjet1_iff]
    refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_zero],
      fun ε hε ↦ ⟨1, one_pos, fun x _ t _ ht _ _ ↦ ?_⟩⟩
    have h0 : 0 ≤ ε * ((0 - t) + ‖x - e₀‖ ^ 2) :=
      mul_nonneg hε.le (add_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
    simpa [e₀] using h0
  · simp only [mem_parabolicSubjet1_iff_neg, neg_zero, mem_parabolicSuperjet1_iff]
    refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_zero],
      fun ε hε ↦ ⟨1, one_pos, fun x _ t _ ht _ _ ↦ ?_⟩⟩
    have h0 : 0 ≤ ε * ((0 - t) + ‖x - e₀‖ ^ 2) :=
      mul_nonneg hε.le (add_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
    simpa [e₀] using h0
  · intro hmem
    rw [mem_parabolicSuperjet1_iff] at hmem
    obtain ⟨δ, hδ, hbound⟩ := hmem.2 (1 / 2) (by norm_num)
    set t : ℝ := -(min δ 1 / 2)
    have hmin : 0 < min δ 1 := lt_min hδ one_pos
    have hle : t ≤ 0 := by
      dsimp [t]
      linarith
    have h0t : 0 - t < δ := by
      have : min δ 1 ≤ δ := min_le_left δ 1
      dsimp [t]
      linarith
    have hineq := hbound e₀ trivial t trivial hle (by simpa [e₀] using hδ) h0t
    have h1 : ⟪(0 : EuclideanSpace ℝ (Fin 2)), e₀ - e₀⟫ = 0 := by simp
    have h2 : (e₀ - e₀).ofLp ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (e₀ - e₀).ofLp) = 0 := by
      simp
    have h3 : ‖e₀ - e₀‖ = 0 := by simp
    rw [h1, h2, h3] at hineq
    dsimp [t] at hineq
    linarith
  · rw [mem_parabolicSubjet1_iff_neg, neg_neg, neg_neg, neg_neg]
    intro hmem
    rw [mem_parabolicSuperjet1_iff] at hmem
    obtain ⟨δ, hδ, hbound⟩ := hmem.2 (1 / 2) (by norm_num)
    set t : ℝ := -(min δ 1 / 2)
    have hmin : 0 < min δ 1 := lt_min hδ one_pos
    have hle : t ≤ 0 := by
      dsimp [t]
      linarith
    have h0t : 0 - t < δ := by
      have : min δ 1 ≤ δ := min_le_left δ 1
      dsimp [t]
      linarith
    have hineq := hbound e₀ trivial t trivial hle (by simpa [e₀] using hδ) h0t
    have h1 : ⟪(0 : EuclideanSpace ℝ (Fin 2)), e₀ - e₀⟫ = 0 := by simp
    have h2 : (e₀ - e₀).ofLp ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (e₀ - e₀).ofLp) = 0 := by
      simp
    have h3 : ‖e₀ - e₀‖ = 0 := by simp
    rw [h1, h2, h3] at hineq
    dsimp [t] at hineq
    linarith

end SemijetWitnesses

end TauCeti.PDE

end
