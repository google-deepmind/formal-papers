module

public import PaperLib.Combinatorics.SimpleGraph.Energy

/-!
# Spectral Moments, $\ell^p$ Spectral Distances, and Graph Cospectralities

This module develops spectral moments, powered and metric $\ell^p$ spectral distances, and graph
cospectralities for finite simple graphs on arbitrary `Fintype` vertex types, building directly on
`SimpleGraph.adjEigenvalues` from `PaperLib.Combinatorics.SimpleGraph.Spectrum` and
`PaperLib.Combinatorics.SimpleGraph.Energy`.

## Main declarations

- **Decidability invariance and spectral moments**:
  `SimpleGraph.adjEigenvalues_congr_decidable`,
  `SimpleGraph.spectralMoment`, `SimpleGraph.spectralMoment_def`,
  `SimpleGraph.spectralMoment_congr_decidable`, `SimpleGraph.spectralMoment_zero`,
  `SimpleGraph.spectralMoment_one`, `SimpleGraph.spectralMoment_two`,
  `SimpleGraph.Iso.spectralMoment_eq`, `SimpleGraph.sum_sub_adjEigenvalues_eq_zero`.
- **Powered and metric $\ell^p$ spectral distances**:
  `SimpleGraph.spectralDistPow`, `SimpleGraph.spectralDistPow_def`,
  `SimpleGraph.spectralDistPow_congr_decidable`, `SimpleGraph.spectralDist`,
  `SimpleGraph.spectralDist_def`, `SimpleGraph.spectralDist_congr_decidable`,
  `SimpleGraph.spectralDistPow_nonneg`, `SimpleGraph.spectralDist_nonneg`,
  `SimpleGraph.spectralDistPow_self`, `SimpleGraph.spectralDist_self`,
  `SimpleGraph.spectralDistPow_symm`, `SimpleGraph.spectralDist_symm`,
  `SimpleGraph.spectralDistPow_one`, `SimpleGraph.spectralDist_one`,
  `SimpleGraph.spectralDistPow_one_eq_spectralDist`, `SimpleGraph.spectralDistPow_two`,
  `SimpleGraph.spectralDist_two`, `SimpleGraph.spectralDistPow_eq_spectralDist_rpow`,
  `SimpleGraph.spectralDistPow_bot_left_one`, `SimpleGraph.spectralDistPow_bot_left_two`,
  `SimpleGraph.forall_adjEigenvalues_eq_iff_charpoly_eq`,
  `SimpleGraph.spectralDistPow_eq_zero_iff`, `SimpleGraph.spectralDist_eq_zero_iff`,
  `SimpleGraph.spectralDistPow_eq_zero_iff_charpoly_eq`,
  `SimpleGraph.spectralDist_eq_zero_iff_charpoly_eq`,
  `SimpleGraph.Iso.spectralDistPow_eq`, `SimpleGraph.Iso.spectralDist_eq`,
  `SimpleGraph.Iso.spectralDistPow_eq_zero`, `SimpleGraph.Iso.spectralDist_eq_zero`,
  `SimpleGraph.spectralDist_triangle`,
  `SimpleGraph.abs_sub_adjEigenvalues_le_half_spectralDistPow_one`,
  `SimpleGraph.abs_sub_adjEigenvalues_le_half_spectralDist_one`,
  `SimpleGraph.spectralDistPow_two_eq_two_mul_card_edgeFinset_sub`.
- **Graph cospectralities**:
  `SimpleGraph.cospectralityPow`, `SimpleGraph.cospectralityPow_def`,
  `SimpleGraph.cospectralityPow_congr_decidable`, `SimpleGraph.cospectrality`,
  `SimpleGraph.cospectrality_def`, `SimpleGraph.cospectrality_congr_decidable`,
  `SimpleGraph.cospectralityPow_nonneg`, `SimpleGraph.cospectrality_nonneg`,
  `SimpleGraph.cospectralityPow_one_eq_cospectrality`,
  `SimpleGraph.cospectralityPow_le_of_mem`, `SimpleGraph.cospectrality_le_of_mem`,
  `SimpleGraph.exists_mem_cospectralityPow_eq`, `SimpleGraph.exists_mem_cospectrality_eq`,
  `SimpleGraph.exists_not_iso_of_two_le_card`,
  `SimpleGraph.cospectralityPow_univ_le_of_not_iso`,
  `SimpleGraph.cospectrality_univ_le_of_not_iso`,
  `SimpleGraph.Iso.cospectralityPow_univ_eq`, `SimpleGraph.Iso.cospectrality_univ_eq`,
  `SimpleGraph.cospectralityPow_eq_cospectrality_rpow`,
  `SimpleGraph.cospectralityPow_univ_eq_zero_iff_exists_cospectral_noniso`,
  `SimpleGraph.cospectrality_univ_eq_zero_iff_exists_cospectral_noniso`.
- **Concrete witnesses on `Fin 2`**:
  `SimpleGraph.not_nonempty_iso_bot_top_fin_two`,
  `SimpleGraph.adjEigenvalues_top_fin_two_zero`, `SimpleGraph.adjEigenvalues_top_fin_two_one`,
  `SimpleGraph.spectralDistPow_bot_top_fin_two_one`,
  `SimpleGraph.spectralDistPow_bot_top_fin_two_two`,
  `SimpleGraph.spectralDist_bot_top_fin_two_two`,
  `SimpleGraph.cospectralityPow_bot_fin_two_one`,
  `SimpleGraph.cospectralityPow_bot_fin_two_two`,
  `SimpleGraph.cospectrality_bot_fin_two_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Decidability Invariance and Spectral Moments -/

section SpectralMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `SimpleGraph.adjEigenvalues` is independent of the `DecidableRel G.Adj` instance. -/
theorem adjEigenvalues_congr_decidable (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @adjEigenvalues V _ _ G d₁ = @adjEigenvalues V _ _ G d₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The `k`-th **spectral moment** `M_k(G) = ∑ i, λᵢ(G) ^ k` of a finite simple graph `G`. -/
noncomputable def spectralMoment (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ k

/-- Definitional expansion of `SimpleGraph.spectralMoment`. -/
theorem spectralMoment_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.spectralMoment k = ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ k := by
  rfl

/-- `SimpleGraph.spectralMoment` is independent of the `DecidableRel G.Adj` instance. -/
theorem spectralMoment_congr_decidable (G : SimpleGraph V) (k : ℕ) (d₁ d₂ : DecidableRel G.Adj) :
    @spectralMoment V _ _ G d₁ k = @spectralMoment V _ _ G d₂ k := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The zeroth spectral moment of a finite simple graph equals the number of vertices. -/
@[simp, grind =]
theorem spectralMoment_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectralMoment 0 = Fintype.card V := by
  simp [spectralMoment_def]

/-- The first spectral moment of any finite simple graph is `0`. -/
@[simp, grind =]
theorem spectralMoment_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectralMoment 1 = 0 := by
  simp [spectralMoment_def, G.sum_adjEigenvalues_eq_zero]

/-- The second spectral moment of a finite simple graph equals `2 * #G.edgeFinset`. -/
theorem spectralMoment_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectralMoment 2 = 2 * (G.edgeFinset.card : ℝ) := by
  simpa only [spectralMoment_def] using G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset

/-- Isomorphic finite simple graphs have equal `k`-th spectral moments for every `k : ℕ`. -/
theorem Iso.spectralMoment_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    G.spectralMoment k = H.spectralMoment k := by
  rw [spectralMoment_def, spectralMoment_def, e.adjEigenvalues_eq]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun _ ↦ rfl

/-- The sum of coordinatewise eigenvalue differences between two graphs of equal order is `0`. -/
theorem sum_sub_adjEigenvalues_eq_zero {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Fintype.card V = Fintype.card W) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i - H.adjEigenvalues (i.cast h)) = 0 := by
  rw [Finset.sum_sub_distrib, G.sum_adjEigenvalues_eq_zero, zero_sub]
  have hH :
      ∑ i : Fin (Fintype.card V), H.adjEigenvalues (i.cast h) =
        ∑ j : Fin (Fintype.card W), H.adjEigenvalues j :=
    Fintype.sum_equiv (finCongr h) _ _ fun _ ↦ rfl
  rw [hH, H.sum_adjEigenvalues_eq_zero, neg_zero]

end SpectralMoments

/-! ### 2. Powered and Metric $\ell^p$ Spectral Distances -/

section SpectralDistance

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The **powered $\ell^p$ spectral distance** `σ^(p)(G, H) = ∑ i, |λᵢ(G) - λᵢ(H)| ^ p` between
two finite simple graphs `G` and `H` of equal vertex cardinality. -/
noncomputable def spectralDistPow (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) (p : ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i - H.adjEigenvalues (i.cast h)| ^ p

/-- Definitional expansion of `SimpleGraph.spectralDistPow`. -/
theorem spectralDistPow_def (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) (p : ℝ) :
    G.spectralDistPow H h p =
      ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i - H.adjEigenvalues (i.cast h)| ^ p :=
  rfl

/-- `SimpleGraph.spectralDistPow` is independent of the `DecidableRel` instances on `G` and `H`. -/
theorem spectralDistPow_congr_decidable (G : SimpleGraph V) (H : SimpleGraph W)
    (dG₁ dG₂ : DecidableRel G.Adj) (dH₁ dH₂ : DecidableRel H.Adj)
    (h : Fintype.card V = Fintype.card W) (p : ℝ) :
    @spectralDistPow V W _ _ _ _ G H dG₁ dH₁ h p =
      @spectralDistPow V W _ _ _ _ G H dG₂ dH₂ h p := by
  cases Subsingleton.elim dG₁ dG₂
  cases Subsingleton.elim dH₁ dH₂
  rfl

/-- The **$\ell^p$ spectral distance** `σ_p(G, H) = (∑ i, |λᵢ(G) - λᵢ(H)| ^ p) ^ (1 / p)` between
two finite simple graphs `G` and `H` of equal vertex cardinality. -/
noncomputable def spectralDist (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) (p : ℝ) : ℝ :=
  (G.spectralDistPow H h p) ^ (1 / p)

/-- Definitional expansion of `SimpleGraph.spectralDist`. -/
theorem spectralDist_def (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) (p : ℝ) :
    G.spectralDist H h p = (G.spectralDistPow H h p) ^ (1 / p) :=
  rfl

/-- `SimpleGraph.spectralDist` is independent of the `DecidableRel` instances on `G` and `H`. -/
theorem spectralDist_congr_decidable (G : SimpleGraph V) (H : SimpleGraph W)
    (dG₁ dG₂ : DecidableRel G.Adj) (dH₁ dH₂ : DecidableRel H.Adj)
    (h : Fintype.card V = Fintype.card W) (p : ℝ) :
    @spectralDist V W _ _ _ _ G H dG₁ dH₁ h p =
      @spectralDist V W _ _ _ _ G H dG₂ dH₂ h p := by
  cases Subsingleton.elim dG₁ dG₂
  cases Subsingleton.elim dH₁ dH₂
  rfl

/-- The powered $\ell^p$ spectral distance is nonnegative for every real exponent `p`. -/
theorem spectralDistPow_nonneg (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) (p : ℝ) :
    0 ≤ G.spectralDistPow H h p :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- The $\ell^p$ spectral distance is nonnegative for every real exponent `p`. -/
theorem spectralDist_nonneg (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) (p : ℝ) :
    0 ≤ G.spectralDist H h p :=
  Real.rpow_nonneg (G.spectralDistPow_nonneg H h p) (1 / p)

/-- For `0 < p`, the powered $\ell^p$ spectral distance from a graph to itself is `0`. -/
theorem spectralDistPow_self (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) :
    G.spectralDistPow G rfl p = 0 := by
  simp [spectralDistPow_def, Real.zero_rpow hp.ne']

/-- For `0 < p`, the $\ell^p$ spectral distance from a graph to itself is `0`. -/
theorem spectralDist_self (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) :
    G.spectralDist G rfl p = 0 := by
  rw [spectralDist_def, G.spectralDistPow_self hp, Real.zero_rpow (one_div_pos.mpr hp).ne']

/-- The powered $\ell^p$ spectral distance is symmetric in its two graph arguments. -/
theorem spectralDistPow_symm (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) (p : ℝ) :
    G.spectralDistPow H h p = H.spectralDistPow G h.symm p := by
  rw [spectralDistPow_def, spectralDistPow_def]
  refine Fintype.sum_equiv (finCongr h) _ _ fun i ↦ ?_
  have hcast : (i.cast h).cast h.symm = i := Fin.ext rfl
  simp only [finCongr_apply, hcast, abs_sub_comm]

/-- The $\ell^p$ spectral distance is symmetric in its two graph arguments. -/
theorem spectralDist_symm (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) (p : ℝ) :
    G.spectralDist H h p = H.spectralDist G h.symm p := by
  rw [spectralDist_def, spectralDist_def, G.spectralDistPow_symm H h p]

/-- At `p = 1`, `spectralDistPow` equals the $\ell^1$ sum of absolute eigenvalue differences. -/
theorem spectralDistPow_one (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) :
    G.spectralDistPow H h 1 =
      ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i - H.adjEigenvalues (i.cast h)| := by
  simp [spectralDistPow_def]

/-- At `p = 1`, `spectralDist` equals the $\ell^1$ sum of absolute eigenvalue differences. -/
theorem spectralDist_one (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) :
    G.spectralDist H h 1 =
      ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i - H.adjEigenvalues (i.cast h)| := by
  simp [spectralDist_def, spectralDistPow_one]

/-- At `p = 1`, `spectralDistPow` and `spectralDist` coincide. -/
theorem spectralDistPow_one_eq_spectralDist (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) :
    G.spectralDistPow H h 1 = G.spectralDist H h 1 := by
  rw [spectralDistPow_one, spectralDist_one]

/-- At `p = 2`, `spectralDistPow` equals the sum of squared eigenvalue differences. -/
theorem spectralDistPow_two (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) :
    G.spectralDistPow H h 2 =
      ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i - H.adjEigenvalues (i.cast h)) ^ 2 := by
  rw [spectralDistPow_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- At `p = 2`, `spectralDist` equals the square root of `spectralDistPow`. -/
theorem spectralDist_two (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) :
    G.spectralDist H h 2 = Real.sqrt (G.spectralDistPow H h 2) := by
  rw [spectralDist_def, Real.sqrt_eq_rpow]

/-- For `0 < p`, raising `G.spectralDist H h p` to the `p`-th power recovers
`G.spectralDistPow H h p`. -/
theorem spectralDistPow_eq_spectralDist_rpow (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) {p : ℝ}
    (hp : 0 < p) :
    G.spectralDistPow H h p = (G.spectralDist H h p) ^ p := by
  rw [spectralDist_def, ← Real.rpow_mul (G.spectralDistPow_nonneg H h p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The $\ell^1$ spectral distance from the edgeless graph `⊥` to `G` equals the graph energy
`G.energy`. -/
theorem spectralDistPow_bot_left_one [DecidableRel (⊥ : SimpleGraph V).Adj] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (⊥ : SimpleGraph V).spectralDistPow G rfl 1 = G.energy := by
  rw [spectralDistPow_one, energy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- The squared Euclidean spectral distance from the edgeless graph `⊥` to `G` equals
`2 * #G.edgeFinset`. -/
theorem spectralDistPow_bot_left_two [DecidableRel (⊥ : SimpleGraph V).Adj] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (⊥ : SimpleGraph V).spectralDistPow G rfl 2 = 2 * (G.edgeFinset.card : ℝ) := by
  rw [spectralDistPow_two, ← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Two finite simple graphs of equal order have identical ordered real adjacency eigenvalue tuples
if and only if their real adjacency characteristic polynomials coincide. -/
theorem forall_adjEigenvalues_eq_iff_charpoly_eq (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) :
    (∀ i : Fin (Fintype.card V), G.adjEigenvalues i = H.adjEigenvalues (i.cast h)) ↔
      (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
  constructor
  · intro hi
    rw [G.charpoly_adjMatrix_real_eq_prod, H.charpoly_adjMatrix_real_eq_prod]
    exact Fintype.prod_equiv (finCongr h) _ _ fun i ↦ by rw [hi i]; rfl
  · intro hchar i
    have hlist : List.ofFn G.adjEigenvalues = List.ofFn H.adjEigenvalues := by
      rw [adjEigenvalues_def, adjEigenvalues_def,
        ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
        ← H.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, hchar]
    have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
    have hiW : i.val < Fintype.card W := h ▸ i.isLt
    simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
    exact hget.trans (congrArg H.adjEigenvalues (Fin.ext rfl))

/-- For `0 < p`, `G.spectralDistPow H h p = 0` if and only if `G` and `H` have identical ordered
real adjacency eigenvalues. -/
theorem spectralDistPow_eq_zero_iff (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) {p : ℝ} (hp : 0 < p) :
    G.spectralDistPow H h p = 0 ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = H.adjEigenvalues (i.cast h) := by
  rw [spectralDistPow_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p]
  refine ⟨fun h0 i ↦ ?_, fun hi i _ ↦ by simp [hi i, Real.zero_rpow hp.ne']⟩
  have hr : |G.adjEigenvalues i - H.adjEigenvalues (i.cast h)| = 0 :=
    (Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp (h0 i (Finset.mem_univ i))
  exact sub_eq_zero.mp (abs_eq_zero.mp hr)

/-- For `0 < p`, `G.spectralDist H h p = 0` if and only if `G` and `H` have identical ordered real
adjacency eigenvalues. -/
theorem spectralDist_eq_zero_iff (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) {p : ℝ} (hp : 0 < p) :
    G.spectralDist H h p = 0 ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = H.adjEigenvalues (i.cast h) := by
  rw [spectralDist_def,
    Real.rpow_eq_zero (G.spectralDistPow_nonneg H h p) (one_div_pos.mpr hp).ne',
    G.spectralDistPow_eq_zero_iff H h hp]

/-- For `0 < p`, `G.spectralDistPow H h p = 0` if and only if `G` and `H` are cospectral over `ℝ`.
-/
theorem spectralDistPow_eq_zero_iff_charpoly_eq (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) {p : ℝ}
    (hp : 0 < p) :
    G.spectralDistPow H h p = 0 ↔ (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly :=
  (G.spectralDistPow_eq_zero_iff H h hp).trans (G.forall_adjEigenvalues_eq_iff_charpoly_eq H h)

/-- For `0 < p`, `G.spectralDist H h p = 0` if and only if `G` and `H` are cospectral over `ℝ`. -/
theorem spectralDist_eq_zero_iff_charpoly_eq (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) {p : ℝ}
    (hp : 0 < p) :
    G.spectralDist H h p = 0 ↔ (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly :=
  (G.spectralDist_eq_zero_iff H h hp).trans (G.forall_adjEigenvalues_eq_iff_charpoly_eq H h)

/-- The powered $\ell^p$ spectral distance is invariant under graph isomorphisms in both arguments.
-/
theorem Iso.spectralDistPow_eq {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂)
    (h₁ : Fintype.card V₁ = Fintype.card W₁) (h₂ : Fintype.card V₂ = Fintype.card W₂) (p : ℝ) :
    G₁.spectralDistPow H₁ h₁ p = G₂.spectralDistPow H₂ h₂ p := by
  rw [spectralDistPow_def, spectralDistPow_def, e₁.adjEigenvalues_eq, e₂.adjEigenvalues_eq]
  refine Fintype.sum_equiv (finCongr (Fintype.card_congr e₁.toEquiv)) _ _ fun i ↦ ?_
  have hcast :
      (i.cast h₁).cast (Fintype.card_congr e₂.toEquiv) =
        (i.cast (Fintype.card_congr e₁.toEquiv)).cast h₂ :=
    Fin.ext rfl
  simp only [Function.comp_apply, finCongr_apply, hcast]

/-- The $\ell^p$ spectral distance is invariant under graph isomorphisms in both arguments. -/
theorem Iso.spectralDist_eq {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂)
    (h₁ : Fintype.card V₁ = Fintype.card W₁) (h₂ : Fintype.card V₂ = Fintype.card W₂) (p : ℝ) :
    G₁.spectralDist H₁ h₁ p = G₂.spectralDist H₂ h₂ p := by
  rw [spectralDist_def, spectralDist_def, e₁.spectralDistPow_eq e₂ h₁ h₂ p]

/-- For `0 < p`, isomorphic finite simple graphs have zero powered $\ell^p$ spectral distance. -/
theorem Iso.spectralDistPow_eq_zero {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (h : Fintype.card V = Fintype.card W) {p : ℝ} (hp : 0 < p) :
    G.spectralDistPow H h p = 0 := by
  rw [e.spectralDistPow_eq Iso.refl h rfl p, H.spectralDistPow_self hp]

/-- For `0 < p`, isomorphic finite simple graphs have zero $\ell^p$ spectral distance. -/
theorem Iso.spectralDist_eq_zero {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (h : Fintype.card V = Fintype.card W) {p : ℝ} (hp : 0 < p) :
    G.spectralDist H h p = 0 := by
  rw [e.spectralDist_eq Iso.refl h rfl p, H.spectralDist_self hp]

/-- **Triangle inequality** for the $\ell^p$ spectral distance when `1 ≤ p`. -/
theorem spectralDist_triangle {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph U)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (h₁ : Fintype.card V = Fintype.card W) (h₂ : Fintype.card W = Fintype.card U)
    {p : ℝ} (hp : 1 ≤ p) :
    G.spectralDist K (h₁.trans h₂) p ≤ G.spectralDist H h₁ p + H.spectralDist K h₂ p := by
  let f : Fin (Fintype.card V) → ℝ := fun i ↦ G.adjEigenvalues i - H.adjEigenvalues (i.cast h₁)
  let g : Fin (Fintype.card V) → ℝ :=
    fun i ↦ H.adjEigenvalues (i.cast h₁) - K.adjEigenvalues (i.cast (h₁.trans h₂))
  have hmink := Real.Lp_add_le (Finset.univ : Finset (Fin (Fintype.card V))) f g hp
  have hlhs :
      (∑ i : Fin (Fintype.card V), |f i + g i| ^ p) ^ (1 / p) =
        G.spectralDist K (h₁.trans h₂) p := by
    rw [spectralDist_def, spectralDistPow_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, g, sub_add_sub_cancel]
  have hrhs₁ :
      (∑ i : Fin (Fintype.card V), |f i| ^ p) ^ (1 / p) = G.spectralDist H h₁ p := by
    rw [spectralDist_def, spectralDistPow_def]
  have hrhs₂ :
      (∑ i : Fin (Fintype.card V), |g i| ^ p) ^ (1 / p) = H.spectralDist K h₂ p := by
    rw [spectralDist_def, spectralDistPow_def]
    congr 1
    refine Fintype.sum_equiv (finCongr h₁) _ _ fun i ↦ ?_
    have hcast : i.cast (h₁.trans h₂) = (i.cast h₁).cast h₂ := Fin.ext rfl
    simp only [g, finCongr_apply, hcast]
  rwa [hlhs, hrhs₁, hrhs₂] at hmink

/-- **Manhattan eigenvalue-difference bound** (powered form): every individual eigenvalue difference
between two graphs of equal order is at most half their $\ell^1$ spectral distance. -/
theorem abs_sub_adjEigenvalues_le_half_spectralDistPow_one (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W)
    (j : Fin (Fintype.card V)) :
    |G.adjEigenvalues j - H.adjEigenvalues (j.cast h)| ≤ G.spectralDistPow H h 1 / 2 := by
  let d : Fin (Fintype.card V) → ℝ := fun i ↦ G.adjEigenvalues i - H.adjEigenvalues (i.cast h)
  have hsum : d j + ∑ i ∈ Finset.univ.erase j, d i = 0 := by
    rw [Finset.add_sum_erase Finset.univ d (Finset.mem_univ j)]
    exact G.sum_sub_adjEigenvalues_eq_zero H h
  have hd_eq : d j = -(∑ i ∈ Finset.univ.erase j, d i) := by linarith
  have habs_le : |d j| ≤ ∑ i ∈ Finset.univ.erase j, |d i| := by
    rw [hd_eq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : |d j| + ∑ i ∈ Finset.univ.erase j, |d i| = G.spectralDistPow H h 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ |d i|) (Finset.mem_univ j),
      G.spectralDistPow_one H h]
  linarith

/-- **Manhattan eigenvalue-difference bound**: every individual eigenvalue difference between two
graphs of equal order is at most half their $\ell^1$ spectral distance `G.spectralDist H h 1`. -/
theorem abs_sub_adjEigenvalues_le_half_spectralDist_one (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W)
    (j : Fin (Fintype.card V)) :
    |G.adjEigenvalues j - H.adjEigenvalues (j.cast h)| ≤ G.spectralDist H h 1 / 2 := by
  rw [← G.spectralDistPow_one_eq_spectralDist H h]
  exact G.abs_sub_adjEigenvalues_le_half_spectralDistPow_one H h j

/-- **Two-graph squared Euclidean expansion**: the squared $\ell^2$ spectral distance expands in
terms of edge counts and the ordered spectral inner product. -/
theorem spectralDistPow_two_eq_two_mul_card_edgeFinset_sub (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : Fintype.card V = Fintype.card W) :
    G.spectralDistPow H h 2 =
      2 * (G.edgeFinset.card : ℝ) + 2 * (H.edgeFinset.card : ℝ) -
        2 * ∑ i : Fin (Fintype.card V), G.adjEigenvalues i * H.adjEigenvalues (i.cast h) := by
  rw [G.spectralDistPow_two H h]
  have hexp :
      ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i - H.adjEigenvalues (i.cast h)) ^ 2 =
        ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 +
          ∑ i : Fin (Fintype.card V), H.adjEigenvalues (i.cast h) ^ 2 -
            2 * ∑ i : Fin (Fintype.card V), G.adjEigenvalues i * H.adjEigenvalues (i.cast h) := by
    have hpoint :
        ∀ i : Fin (Fintype.card V),
          (G.adjEigenvalues i - H.adjEigenvalues (i.cast h)) ^ 2 =
            G.adjEigenvalues i ^ 2 + H.adjEigenvalues (i.cast h) ^ 2 -
              2 * (G.adjEigenvalues i * H.adjEigenvalues (i.cast h)) := fun _ ↦ by ring
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hH :
      ∑ i : Fin (Fintype.card V), H.adjEigenvalues (i.cast h) ^ 2 =
        ∑ j : Fin (Fintype.card W), H.adjEigenvalues j ^ 2 :=
    Fintype.sum_equiv (finCongr h) _ _ fun _ ↦ rfl
  rw [hexp, hH, G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset,
    H.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]

end SpectralDistance

/-! ### 3. Graph Cospectralities -/

section Cospectrality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **powered $\ell^p$ cospectrality** `cs^(p)(G; ℱ)` of a finite simple graph `G` relative to
a family `ℱ` of graphs on `V`, defined as the infimum of `σ^(p)(G, H)` over all `H ∈ ℱ` not
isomorphic to `G`. -/
noncomputable def cospectralityPow (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) : ℝ :=
  sInf {d : ℝ | ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H) ∧
    d = @spectralDistPow V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p}

/-- Definitional expansion of `SimpleGraph.cospectralityPow`. -/
theorem cospectralityPow_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) :
    G.cospectralityPow p ℱ =
      sInf {d : ℝ | ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H) ∧
        d = @spectralDistPow V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p} :=
  rfl

/-- `SimpleGraph.cospectralityPow` is independent of the `DecidableRel G.Adj` instance. -/
theorem cospectralityPow_congr_decidable (G : SimpleGraph V) (p : ℝ) (ℱ : Set (SimpleGraph V))
    (d₁ d₂ : DecidableRel G.Adj) :
    @cospectralityPow V _ _ G d₁ p ℱ = @cospectralityPow V _ _ G d₂ p ℱ := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The **$\ell^p$ cospectrality** `cs_p(G; ℱ)` of a finite simple graph `G` relative to a family
`ℱ` of graphs on `V`, defined as the infimum of `σ_p(G, H)` over all `H ∈ ℱ` not isomorphic to
`G`. -/
noncomputable def cospectrality (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) : ℝ :=
  sInf {d : ℝ | ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H) ∧
    d = @spectralDist V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p}

/-- Definitional expansion of `SimpleGraph.cospectrality`. -/
theorem cospectrality_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) :
    G.cospectrality p ℱ =
      sInf {d : ℝ | ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H) ∧
        d = @spectralDist V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p} :=
  rfl

/-- `SimpleGraph.cospectrality` is independent of the `DecidableRel G.Adj` instance. -/
theorem cospectrality_congr_decidable (G : SimpleGraph V) (p : ℝ) (ℱ : Set (SimpleGraph V))
    (d₁ d₂ : DecidableRel G.Adj) :
    @cospectrality V _ _ G d₁ p ℱ = @cospectrality V _ _ G d₂ p ℱ := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The powered $\ell^p$ cospectrality is nonnegative. -/
theorem cospectralityPow_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) :
    0 ≤ G.cospectralityPow p ℱ := by
  rw [cospectralityPow_def]
  refine Real.sInf_nonneg ?_
  rintro d ⟨H, -, -, rfl⟩
  exact @spectralDistPow_nonneg V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p

/-- The $\ell^p$ cospectrality is nonnegative. -/
theorem cospectrality_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) :
    0 ≤ G.cospectrality p ℱ := by
  rw [cospectrality_def]
  refine Real.sInf_nonneg ?_
  rintro d ⟨H, -, -, rfl⟩
  exact @spectralDist_nonneg V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p

/-- At `p = 1`, `cospectralityPow` and `cospectrality` coincide. -/
theorem cospectralityPow_one_eq_cospectrality (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℱ : Set (SimpleGraph V)) :
    G.cospectralityPow 1 ℱ = G.cospectrality 1 ℱ := by
  rw [cospectralityPow_def, cospectrality_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨H, hH, hni, rfl⟩
    exact ⟨H, hH, hni,
      @spectralDistPow_one_eq_spectralDist V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl⟩
  · rintro ⟨H, hH, hni, rfl⟩
    exact ⟨H, hH, hni,
      (@spectralDistPow_one_eq_spectralDist V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl).symm⟩

/-- Upper bound for `cospectralityPow` from any non-isomorphic member `H ∈ ℱ`. -/
theorem cospectralityPow_le_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H ∈ ℱ)
    (hni : ¬ Nonempty (G ≃g H)) :
    G.cospectralityPow p ℱ ≤ G.spectralDistPow H rfl p := by
  rw [cospectralityPow_def]
  refine csInf_le ⟨0, ?_⟩ ⟨H, hH, hni, spectralDistPow_congr_decidable G H _ _ _ _ rfl p⟩
  rintro d ⟨K, -, -, rfl⟩
  exact @spectralDistPow_nonneg V V _ _ _ _ G K _ (Classical.decRel K.Adj) rfl p

/-- Upper bound for `cospectrality` from any non-isomorphic member `H ∈ ℱ`. -/
theorem cospectrality_le_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H ∈ ℱ)
    (hni : ¬ Nonempty (G ≃g H)) :
    G.cospectrality p ℱ ≤ G.spectralDist H rfl p := by
  rw [cospectrality_def]
  refine csInf_le ⟨0, ?_⟩ ⟨H, hH, hni, spectralDist_congr_decidable G H _ _ _ _ rfl p⟩
  rintro d ⟨K, -, -, rfl⟩
  exact @spectralDist_nonneg V V _ _ _ _ G K _ (Classical.decRel K.Adj) rfl p

private lemma finite_simpleGraph_type {α : Type*} [Finite α] : Finite (SimpleGraph α) :=
  Finite.of_injective (fun G : SimpleGraph α ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h

/-- Whenever `ℱ` contains a graph not isomorphic to `G`, the infimum defining
`G.cospectralityPow p ℱ` is attained by some non-isomorphic `H ∈ ℱ`. -/
theorem exists_mem_cospectralityPow_eq (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) (hℱ : ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H)) :
    ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H) ∧
      G.cospectralityPow p ℱ =
        @spectralDistPow V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p := by
  let S : Set ℝ :=
    {d : ℝ | ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H) ∧
      d = @spectralDistPow V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p}
  have hS_ne : S.Nonempty := by
    obtain ⟨H, hH, hni⟩ := hℱ
    exact ⟨@spectralDistPow V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p, H, hH, hni, rfl⟩
  have hS_fin : S.Finite := by
    have : Finite (SimpleGraph V) := finite_simpleGraph_type
    refine (Set.finite_range
      (fun H : SimpleGraph V ↦
        @spectralDistPow V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p)).subset ?_
    rintro d ⟨H, -, -, rfl⟩
    exact ⟨H, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro d ⟨H, -, -, rfl⟩
    exact @spectralDistPow_nonneg V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p
  have hmem : sInf S ∈ S := hS_fin.isClosed.csInf_mem hS_ne hS_bdd
  obtain ⟨H, hH, hni, hEq⟩ := hmem
  exact ⟨H, hH, hni, by rw [cospectralityPow_def]; exact hEq⟩

/-- Whenever `ℱ` contains a graph not isomorphic to `G`, the infimum defining
`G.cospectrality p ℱ` is attained by some non-isomorphic `H ∈ ℱ`. -/
theorem exists_mem_cospectrality_eq (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (ℱ : Set (SimpleGraph V)) (hℱ : ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H)) :
    ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H) ∧
      G.cospectrality p ℱ =
        @spectralDist V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p := by
  let S : Set ℝ :=
    {d : ℝ | ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H) ∧
      d = @spectralDist V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p}
  have hS_ne : S.Nonempty := by
    obtain ⟨H, hH, hni⟩ := hℱ
    exact ⟨@spectralDist V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p, H, hH, hni, rfl⟩
  have hS_fin : S.Finite := by
    have : Finite (SimpleGraph V) := finite_simpleGraph_type
    refine (Set.finite_range
      (fun H : SimpleGraph V ↦
        @spectralDist V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p)).subset ?_
    rintro d ⟨H, -, -, rfl⟩
    exact ⟨H, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro d ⟨H, -, -, rfl⟩
    exact @spectralDist_nonneg V V _ _ _ _ G H _ (Classical.decRel H.Adj) rfl p
  have hmem : sInf S ∈ S := hS_fin.isClosed.csInf_mem hS_ne hS_bdd
  obtain ⟨H, hH, hni, hEq⟩ := hmem
  exact ⟨H, hH, hni, by rw [cospectrality_def]; exact hEq⟩

end Cospectrality

section ExistsNotIso

variable {V : Type*} [Fintype V]

/-- On any finite vertex set with at least two vertices, every simple graph admits a non-isomorphic
simple graph on the same vertex set. -/
theorem exists_not_iso_of_two_le_card (G : SimpleGraph V) (hc : 2 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V, ¬ Nonempty (G ≃g H) := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  by_cases hbot : G = ⊥
  · refine ⟨⊤, fun ⟨e⟩ ↦ ?_⟩
    have hadj : (⊤ : SimpleGraph V).Adj (e u) (e v) := e.injective.ne huv
    have hG : G.Adj u v := (e.map_rel_iff).mp hadj
    rw [hbot] at hG
    exact hG
  · refine ⟨⊥, fun ⟨e⟩ ↦ hbot ?_⟩
    ext x y
    simp only [bot_adj, iff_false]
    intro hxy
    exact (e.map_rel_iff).mpr hxy

end ExistsNotIso

section CospectralityUniv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper bound for universal `cospectralityPow` from any non-isomorphic graph `H` on an arbitrary
vertex type `W` of the same cardinality. -/
theorem cospectralityPow_univ_le_of_not_iso {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Fintype.card V = Fintype.card W) (p : ℝ) (hni : ¬ Nonempty (G ≃g H)) :
    G.cospectralityPow p Set.univ ≤ G.spectralDistPow H h p := by
  let e : W ≃ V := (Fintype.equivOfCardEq h).symm
  let H' : SimpleGraph V := H.map e.toEmbedding
  let iso : H ≃g H' := SimpleGraph.Iso.map e H
  have hni' : ¬ Nonempty (G ≃g H') := fun ⟨f⟩ ↦ hni ⟨f.trans iso.symm⟩
  let _ : DecidableRel H'.Adj := Classical.decRel H'.Adj
  calc
    G.cospectralityPow p Set.univ
        ≤ G.spectralDistPow H' rfl p :=
          G.cospectralityPow_le_of_mem p Set.univ (Set.mem_univ H') hni'
    _ = G.spectralDistPow H h p :=
          Iso.refl.spectralDistPow_eq iso.symm rfl h p

/-- Upper bound for universal `cospectrality` from any non-isomorphic graph `H` on an arbitrary
vertex type `W` of the same cardinality. -/
theorem cospectrality_univ_le_of_not_iso {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Fintype.card V = Fintype.card W) (p : ℝ) (hni : ¬ Nonempty (G ≃g H)) :
    G.cospectrality p Set.univ ≤ G.spectralDist H h p := by
  let e : W ≃ V := (Fintype.equivOfCardEq h).symm
  let H' : SimpleGraph V := H.map e.toEmbedding
  let iso : H ≃g H' := SimpleGraph.Iso.map e H
  have hni' : ¬ Nonempty (G ≃g H') := fun ⟨f⟩ ↦ hni ⟨f.trans iso.symm⟩
  let _ : DecidableRel H'.Adj := Classical.decRel H'.Adj
  calc
    G.cospectrality p Set.univ
        ≤ G.spectralDist H' rfl p :=
          G.cospectrality_le_of_mem p Set.univ (Set.mem_univ H') hni'
    _ = G.spectralDist H h p :=
          Iso.refl.spectralDist_eq iso.symm rfl h p

/-- Universal powered $\ell^p$ cospectrality is invariant under graph isomorphism. -/
theorem Iso.cospectralityPow_univ_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (p : ℝ) :
    G.cospectralityPow p Set.univ = H.cospectralityPow p Set.univ := by
  rw [cospectralityPow_def, cospectralityPow_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨K, hni, rfl⟩
    let K' : SimpleGraph W := K.map e.toEquiv.toEmbedding
    let iso : K ≃g K' := SimpleGraph.Iso.map e.toEquiv K
    refine ⟨K', fun ⟨f⟩ ↦ hni ⟨(e.trans f).trans iso.symm⟩, ?_⟩
    let _ : DecidableRel K.Adj := Classical.decRel K.Adj
    let _ : DecidableRel K'.Adj := Classical.decRel K'.Adj
    exact e.spectralDistPow_eq iso rfl rfl p
  · rintro ⟨K, hni, rfl⟩
    let K' : SimpleGraph V := K.map e.symm.toEquiv.toEmbedding
    let iso : K ≃g K' := SimpleGraph.Iso.map e.symm.toEquiv K
    refine ⟨K', fun ⟨f⟩ ↦ hni ⟨(e.symm.trans f).trans iso.symm⟩, ?_⟩
    let _ : DecidableRel K.Adj := Classical.decRel K.Adj
    let _ : DecidableRel K'.Adj := Classical.decRel K'.Adj
    exact e.symm.spectralDistPow_eq iso rfl rfl p

/-- Universal $\ell^p$ cospectrality is invariant under graph isomorphism. -/
theorem Iso.cospectrality_univ_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (p : ℝ) :
    G.cospectrality p Set.univ = H.cospectrality p Set.univ := by
  rw [cospectrality_def, cospectrality_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨K, hni, rfl⟩
    let K' : SimpleGraph W := K.map e.toEquiv.toEmbedding
    let iso : K ≃g K' := SimpleGraph.Iso.map e.toEquiv K
    refine ⟨K', fun ⟨f⟩ ↦ hni ⟨(e.trans f).trans iso.symm⟩, ?_⟩
    let _ : DecidableRel K.Adj := Classical.decRel K.Adj
    let _ : DecidableRel K'.Adj := Classical.decRel K'.Adj
    exact e.spectralDist_eq iso rfl rfl p
  · rintro ⟨K, hni, rfl⟩
    let K' : SimpleGraph V := K.map e.symm.toEquiv.toEmbedding
    let iso : K ≃g K' := SimpleGraph.Iso.map e.symm.toEquiv K
    refine ⟨K', fun ⟨f⟩ ↦ hni ⟨(e.symm.trans f).trans iso.symm⟩, ?_⟩
    let _ : DecidableRel K.Adj := Classical.decRel K.Adj
    let _ : DecidableRel K'.Adj := Classical.decRel K'.Adj
    exact e.symm.spectralDist_eq iso rfl rfl p

/-- For `0 < p` and a family `ℱ` containing at least one graph not isomorphic to `G`,
`G.cospectralityPow p ℱ = (G.cospectrality p ℱ) ^ p`. -/
theorem cospectralityPow_eq_cospectrality_rpow (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ}
    (hp : 0 < p) (ℱ : Set (SimpleGraph V)) (hℱ : ∃ H ∈ ℱ, ¬ Nonempty (G ≃g H)) :
    G.cospectralityPow p ℱ = (G.cospectrality p ℱ) ^ p := by
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH, hni, hEq⟩ := G.exists_mem_cospectrality_eq p ℱ hℱ
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    calc
      G.cospectralityPow p ℱ
          ≤ G.spectralDistPow H rfl p := G.cospectralityPow_le_of_mem p ℱ hH hni
      _ = (G.spectralDist H rfl p) ^ p := G.spectralDistPow_eq_spectralDist_rpow H rfl hp
      _ = (G.cospectrality p ℱ) ^ p := by rw [← hEq]
  · obtain ⟨H, hH, hni, hEq⟩ := G.exists_mem_cospectralityPow_eq p ℱ hℱ
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    have hle : G.cospectrality p ℱ ≤ G.spectralDist H rfl p :=
      G.cospectrality_le_of_mem p ℱ hH hni
    calc
      (G.cospectrality p ℱ) ^ p
          ≤ (G.spectralDist H rfl p) ^ p :=
            Real.rpow_le_rpow (G.cospectrality_nonneg p ℱ) hle hp.le
      _ = G.spectralDistPow H rfl p := (G.spectralDistPow_eq_spectralDist_rpow H rfl hp).symm
      _ = G.cospectralityPow p ℱ := hEq.symm

/-- For `0 < p` and `2 ≤ Fintype.card V`, `G.cospectralityPow p Set.univ = 0` if and only if `G`
admits a non-isomorphic cospectral mate on `V`. -/
theorem cospectralityPow_univ_eq_zero_iff_exists_cospectral_noniso (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) (hc : 2 ≤ Fintype.card V) :
    G.cospectralityPow p Set.univ = 0 ↔
      ∃ H : SimpleGraph V, ¬ Nonempty (G ≃g H) ∧
        ∀ [DecidableRel H.Adj], (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
  constructor
  · intro h0
    obtain ⟨K, hKni⟩ := G.exists_not_iso_of_two_le_card hc
    obtain ⟨H, -, hni, hEq⟩ :=
      G.exists_mem_cospectralityPow_eq p Set.univ ⟨K, Set.mem_univ K, hKni⟩
    refine ⟨H, hni, fun [DecidableRel H.Adj] ↦ ?_⟩
    have hdist : G.spectralDistPow H rfl p = 0 := by
      rw [spectralDistPow_congr_decidable G H _ _ _ (Classical.decRel H.Adj) rfl p, ← hEq, h0]
    exact (G.spectralDistPow_eq_zero_iff_charpoly_eq H rfl hp).mp hdist
  · rintro ⟨H, hni, hchar⟩
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    have hle : G.cospectralityPow p Set.univ ≤ G.spectralDistPow H rfl p :=
      G.cospectralityPow_le_of_mem p Set.univ (Set.mem_univ H) hni
    have hdist0 : G.spectralDistPow H rfl p = 0 :=
      (G.spectralDistPow_eq_zero_iff_charpoly_eq H rfl hp).mpr hchar
    exact le_antisymm (hle.trans_eq hdist0) (G.cospectralityPow_nonneg p Set.univ)

/-- For `0 < p` and `2 ≤ Fintype.card V`, `G.cospectrality p Set.univ = 0` if and only if `G`
admits a non-isomorphic cospectral mate on `V`. -/
theorem cospectrality_univ_eq_zero_iff_exists_cospectral_noniso (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) (hc : 2 ≤ Fintype.card V) :
    G.cospectrality p Set.univ = 0 ↔
      ∃ H : SimpleGraph V, ¬ Nonempty (G ≃g H) ∧
        ∀ [DecidableRel H.Adj], (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
  obtain ⟨K, hKni⟩ := G.exists_not_iso_of_two_le_card hc
  rw [← G.cospectralityPow_univ_eq_zero_iff_exists_cospectral_noniso hp hc,
    G.cospectralityPow_eq_cospectrality_rpow hp Set.univ ⟨K, Set.mem_univ K, hKni⟩,
    Real.rpow_eq_zero (G.cospectrality_nonneg p Set.univ) hp.ne']

end CospectralityUniv

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section Witnesses

private lemma eq_bot_or_eq_top_of_fin_two (H : SimpleGraph (Fin 2)) : H = ⊥ ∨ H = ⊤ := by
  by_cases h01 : H.Adj 0 1
  · right; ext u v; fin_cases u <;> fin_cases v <;> simp [h01, h01.symm]
  · left; ext u v; fin_cases u <;> fin_cases v <;>
      simp [h01, show ¬ H.Adj 1 0 from fun h ↦ h01 h.symm]

/-- On `Fin 2`, the edgeless graph `⊥` and the complete graph `⊤` are not isomorphic. -/
theorem not_nonempty_iso_bot_top_fin_two :
    ¬ Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) := by
  rintro ⟨e⟩
  have htop : (⊤ : SimpleGraph (Fin 2)).Adj (e 0) (e 1) := e.injective.ne (by decide)
  exact (e.map_rel_iff).mp htop

private lemma sum_adjEigenvalues_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).adjEigenvalues ⟨0, by decide⟩ +
      (⊤ : SimpleGraph (Fin 2)).adjEigenvalues ⟨1, by decide⟩ = 0 := by
  have hsum0 := (⊤ : SimpleGraph (Fin 2)).sum_adjEigenvalues_eq_zero
  have hfin := Fintype.sum_equiv (finCongr (Fintype.card_fin 2))
    (fun i : Fin (Fintype.card (Fin 2)) ↦ (⊤ : SimpleGraph (Fin 2)).adjEigenvalues i)
    (fun i : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)).adjEigenvalues (i.cast (Fintype.card_fin 2).symm))
    (fun _ ↦ congrArg _ (Fin.ext rfl))
  rw [Fin.sum_univ_two] at hfin
  exact hfin.symm.trans hsum0

/-- The largest real adjacency eigenvalue of `K₂ = (⊤ : SimpleGraph (Fin 2))` is `1`. -/
theorem adjEigenvalues_top_fin_two_zero :
    (⊤ : SimpleGraph (Fin 2)).adjEigenvalues ⟨0, by decide⟩ = 1 := by
  have hsum := sum_adjEigenvalues_top_fin_two
  have hsq :
      (⊤ : SimpleGraph (Fin 2)).adjEigenvalues ⟨0, by decide⟩ ^ 2 +
        (⊤ : SimpleGraph (Fin 2)).adjEigenvalues ⟨1, by decide⟩ ^ 2 = 2 := by
    have h := (⊤ : SimpleGraph (Fin 2)).sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    rw [hcard] at h
    have hfin := Fintype.sum_equiv (finCongr (Fintype.card_fin 2))
      (fun i : Fin (Fintype.card (Fin 2)) ↦ (⊤ : SimpleGraph (Fin 2)).adjEigenvalues i ^ 2)
      (fun i : Fin 2 ↦
        (⊤ : SimpleGraph (Fin 2)).adjEigenvalues (i.cast (Fintype.card_fin 2).symm) ^ 2)
      (fun _ ↦ congrArg (· ^ 2) (congrArg _ (Fin.ext rfl)))
    rw [Fin.sum_univ_two] at hfin
    exact hfin.symm.trans (h.trans (by norm_num))
  have hanti := (⊤ : SimpleGraph (Fin 2)).adjEigenvalues_antitone (a := ⟨0, by decide⟩)
    (b := ⟨1, by decide⟩) (by decide)
  nlinarith

/-- The smallest real adjacency eigenvalue of `K₂ = (⊤ : SimpleGraph (Fin 2))` is `-1`. -/
theorem adjEigenvalues_top_fin_two_one :
    (⊤ : SimpleGraph (Fin 2)).adjEigenvalues ⟨1, by decide⟩ = -1 := by
  have hsum := sum_adjEigenvalues_top_fin_two
  rw [adjEigenvalues_top_fin_two_zero] at hsum
  linarith

/-- On `Fin 2`, `σ^(1)(⊥, ⊤) = 2`. -/
theorem spectralDistPow_bot_top_fin_two_one :
    (⊥ : SimpleGraph (Fin 2)).spectralDistPow ⊤ rfl 1 = 2 := by
  rw [spectralDistPow_bot_left_one, energy_top_fin_two]

/-- On `Fin 2`, `σ^(2)(⊥, ⊤) = 2`. -/
theorem spectralDistPow_bot_top_fin_two_two :
    (⊥ : SimpleGraph (Fin 2)).spectralDistPow ⊤ rfl 2 = 2 := by
  rw [spectralDistPow_bot_left_two]
  have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [hcard]
  norm_num

/-- On `Fin 2`, `σ_2(⊥, ⊤) = √2`. -/
theorem spectralDist_bot_top_fin_two_two :
    (⊥ : SimpleGraph (Fin 2)).spectralDist ⊤ rfl 2 = Real.sqrt 2 := by
  rw [spectralDist_two, spectralDistPow_bot_top_fin_two_two]

private lemma cospectralityPow_bot_fin_two (p : ℝ) :
    (⊥ : SimpleGraph (Fin 2)).cospectralityPow p Set.univ =
      (⊥ : SimpleGraph (Fin 2)).spectralDistPow ⊤ rfl p := by
  rw [cospectralityPow_def]
  have hset :
      {d : ℝ | ∃ H ∈ (Set.univ : Set (SimpleGraph (Fin 2))),
        ¬ Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g H) ∧
        d = @spectralDistPow (Fin 2) (Fin 2) _ _ _ _ ⊥ H _ (Classical.decRel H.Adj) rfl p} =
      {(⊥ : SimpleGraph (Fin 2)).spectralDistPow ⊤ rfl p} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨H, hni, rfl⟩
      rcases eq_bot_or_eq_top_of_fin_two H with rfl | rfl
      · exact absurd ⟨Iso.refl⟩ hni
      · exact spectralDistPow_congr_decidable ⊥ ⊤ _ _ _ _ rfl p
    · rintro rfl
      exact ⟨⊤, not_nonempty_iso_bot_top_fin_two,
        spectralDistPow_congr_decidable ⊥ ⊤ _ _ _ _ rfl p⟩
  rw [hset, csInf_singleton]

/-- On `Fin 2`, the universal $\ell^1$ powered cospectrality of `⊥` equals `2`. -/
theorem cospectralityPow_bot_fin_two_one :
    (⊥ : SimpleGraph (Fin 2)).cospectralityPow 1 Set.univ = 2 := by
  rw [cospectralityPow_bot_fin_two 1, spectralDistPow_bot_top_fin_two_one]

/-- On `Fin 2`, the universal $\ell^2$ powered cospectrality of `⊥` equals `2`. -/
theorem cospectralityPow_bot_fin_two_two :
    (⊥ : SimpleGraph (Fin 2)).cospectralityPow 2 Set.univ = 2 := by
  rw [cospectralityPow_bot_fin_two 2, spectralDistPow_bot_top_fin_two_two]

/-- On `Fin 2`, the universal $\ell^2$ cospectrality of `⊥` equals `√2`. -/
theorem cospectrality_bot_fin_two_two :
    (⊥ : SimpleGraph (Fin 2)).cospectrality 2 Set.univ = Real.sqrt 2 := by
  have hpow :=
    (⊥ : SimpleGraph (Fin 2)).cospectralityPow_eq_cospectrality_rpow (p := 2) (by norm_num)
      Set.univ ⟨⊤, Set.mem_univ ⊤, not_nonempty_iso_bot_top_fin_two⟩
  rw [cospectralityPow_bot_fin_two_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hpow
  have hnonneg : 0 ≤ (⊥ : SimpleGraph (Fin 2)).cospectrality 2 Set.univ :=
    (⊥ : SimpleGraph (Fin 2)).cospectrality_nonneg 2 Set.univ
  have hsq : Real.sqrt ((⊥ : SimpleGraph (Fin 2)).cospectrality 2 Set.univ ^ 2) = Real.sqrt 2 :=
    congrArg Real.sqrt hpow.symm
  rwa [Real.sqrt_sq hnonneg] at hsq

end Witnesses

end SimpleGraph
