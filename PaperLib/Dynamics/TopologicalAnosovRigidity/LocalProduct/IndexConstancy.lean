module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.Basic

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Linear Hyperbolic Model, Compact Conjugacy Invariance, Index Constancy, and Vacuity

This module establishes the dynamics and uniform local product structure of the Euclidean linear
hyperbolic model, the connected-identity non-tautology witness, compact topological conjugacy
invariance of pointwise and uniform local product structure, openness of local-product loci,
Brouwer index uniqueness via invariance of domain, clopen index constancy on compact connected
spaces, and boundary-index vacuity on nonempty compact metric spaces.

## Main declarations

- `Dynamics.linearHyperbolicModel_zpow_natCast`,
  `Dynamics.linearHyperbolicModel_zpow_neg_natCast`,
  `Dynamics.exists_isLocalProductChart_linearHyperbolicModel`,
  `Dynamics.hasUniformLocalProductSplit_linearHyperbolicModel`,
  `Dynamics.not_hasUniformLocalProductSplit_refl`: Euclidean linear hyperbolic model realization
  and connected-identity negative witness.
- `Dynamics.hasLocalProductAt_iff_of_homeomorph_compactSpace`,
  `Dynamics.image_localProductLocus_of_homeomorph_compactSpace`,
  `Dynamics.hasUniformLocalProductSplit_iff_of_homeomorph_compactSpace`,
  `Dynamics.hasUniformLocalProductIndex_iff_of_homeomorph_compactSpace`,
  `Dynamics.hasUniformLocalProduct_iff_of_homeomorph_compactSpace`: compact topological conjugacy
  invariance of pointwise and uniform local product structure.
- `Dynamics.isOpen_localProductLocus`, `Dynamics.isOpen_localProductIndexLocus`,
  `Dynamics.isOpen_localProductRegularLocus`, `Dynamics.isClosed_localProductSingularSet`,
  `Dynamics.IsTwoSidedExpansive.eq_of_mem_localProductIndexLocus`,
  `Dynamics.IsTwoSidedExpansive.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty`,
  `Dynamics.HasUniformLocalProduct.exists_hasUniformLocalProductIndex_of_connectedSpace`,
  `Dynamics.not_hasUniformLocalProductSplit_zero_left`,
  `Dynamics.not_hasUniformLocalProductSplit_zero_right`,
  `Dynamics.not_hasUniformLocalProductIndex_zero`,
  `Dynamics.not_hasUniformLocalProductIndex_self`: openness, Brouwer index uniqueness,
  singular-set criterion, connected index constancy, and boundary-index vacuity.
-/

@[expose] public section

namespace Dynamics

/-! ### Linear hyperbolic model, non-tautology witness, and compact conjugacy invariance -/

section ModelAndConjugacy

/-- Nonnegative integer powers of `Dynamics.linearHyperbolicModel r u` act by scaling the
first factor by `(1 / 2) ^ n` and the second factor by `2 ^ n`. -/
theorem linearHyperbolicModel_zpow_natCast (r u n : ℕ)
    (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
    ((linearHyperbolicModel r u) ^ (n : ℤ)) p =
      (((1 / 2 : ℝ) ^ n) • p.1, ((2 : ℝ) ^ n) • p.2) := by
  rw [homeomorph_zpow_natCast_eq_iterate]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, linearHyperbolicModel_apply, smul_smul, smul_smul,
      pow_succ', pow_succ']

/-- Nonpositive integer powers of `Dynamics.linearHyperbolicModel r u` act by scaling the
first factor by `2 ^ n` and the second factor by `(1 / 2) ^ n`. -/
theorem linearHyperbolicModel_zpow_neg_natCast (r u n : ℕ)
    (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
    ((linearHyperbolicModel r u) ^ (-(n : ℤ))) p =
      (((2 : ℝ) ^ n) • p.1, ((1 / 2 : ℝ) ^ n) • p.2) := by
  rw [show (linearHyperbolicModel r u) ^ (-(n : ℤ)) =
        (linearHyperbolicModel r u).symm ^ (n : ℤ) by rw [zpow_neg, ← inv_zpow]; rfl,
    homeomorph_zpow_natCast_eq_iterate]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, linearHyperbolicModel_symm_apply, smul_smul, smul_smul,
      pow_succ', pow_succ']

private lemma eq_of_pow_two_mul_norm_le {E : Type*} [NormedAddCommGroup E] {v w : E} {C : ℝ}
    (hall : ∀ n : ℕ, (2 : ℝ) ^ n * ‖v - w‖ ≤ C) : v = w := by
  by_contra hne
  have hpos : 0 < ‖v - w‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max C 0 / ‖v - w‖) (by norm_num : (1 : ℝ) < 2)
  have hgt : max C 0 < (2 : ℝ) ^ N * ‖v - w‖ := (div_lt_iff₀ hpos).mp hN
  linarith [hall N, le_max_left C 0]

private lemma mem_stableSet_linearHyperbolicModel_iff {r u : ℕ}
    {p q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)} :
    q ∈ stableSet (linearHyperbolicModel r u) p ↔ q.2 = p.2 := by
  rw [mem_stableSet_iff]
  constructor
  · intro htend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    refine (eq_of_pow_two_mul_norm_le (C := max 1 ((2 : ℝ) ^ N * ‖p.2 - q.2‖)) fun n ↦ ?_).symm
    by_cases hn : n < N
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn.le)
        (norm_nonneg _)).trans (le_max_right _ _)
    · have hlt := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
        linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast, Prod.dist_eq] at hlt
      have hlt2 : dist (((2 : ℝ) ^ n) • p.2) (((2 : ℝ) ^ n) • q.2) < 1 :=
        (le_max_right _ _).trans_lt hlt
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hlt2
      exact hlt2.le.trans (le_max_left _ _)
  · intro h2
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖p.1 - q.1‖)
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖p.1 - q.1‖
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim
    rw [linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast, h2,
      Prod.dist_eq, dist_self, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)]
    exact max_le le_rfl (by positivity)

private lemma mem_unstableSet_linearHyperbolicModel_iff {r u : ℕ}
    {p q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)} :
    q ∈ unstableSet (linearHyperbolicModel r u) p ↔ q.1 = p.1 := by
  rw [unstableSet_eq_stableSet_symm, mem_stableSet_iff]
  have hpow : ∀ n : ℕ, ∀ x, (((linearHyperbolicModel r u).symm) ^ (n : ℤ)) x =
      Prod.swap (((linearHyperbolicModel u r) ^ (n : ℤ)) (Prod.swap x)) := fun n x ↦ by
    rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      ext <;> simp
  have hdist : (fun n : ℕ ↦ dist (((linearHyperbolicModel r u).symm ^ (n : ℤ)) p)
      (((linearHyperbolicModel r u).symm ^ (n : ℤ)) q)) =
      fun n : ℕ ↦ dist (((linearHyperbolicModel u r) ^ (n : ℤ)) (Prod.swap p))
        (((linearHyperbolicModel u r) ^ (n : ℤ)) (Prod.swap q)) := by
    funext n; rw [hpow, hpow, Prod.dist_eq, Prod.dist_eq]; exact max_comm _ _
  rw [hdist, ← mem_stableSet_iff, mem_stableSet_linearHyperbolicModel_iff]
  rfl

private lemma mem_localStableSet_linearHyperbolicModel_iff {r u : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {p q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)} :
    q ∈ localStableSet (linearHyperbolicModel r u) ε p ↔ q.2 = p.2 ∧ dist p.1 q.1 ≤ ε := by
  rw [mem_localStableSet_iff]
  constructor
  · intro hall
    have h0 := hall 0
    simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, Prod.dist_eq] at h0
    refine ⟨(eq_of_pow_two_mul_norm_le (C := ε) fun n ↦ ?_).symm, (le_max_left _ _).trans h0⟩
    have hn : dist (((2 : ℝ) ^ n) • p.2) (((2 : ℝ) ^ n) • q.2) ≤ ε := by
      have h := hall n
      rw [linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast, Prod.dist_eq] at h
      exact (le_max_right _ _).trans h
    rwa [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hn
  · rintro ⟨h2, h1⟩ n
    rw [linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast, h2, Prod.dist_eq,
      dist_self, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)]
    refine max_le ?_ hε
    calc (1 / 2 : ℝ) ^ n * ‖p.1 - q.1‖ ≤ 1 * ‖p.1 - q.1‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg _)
      _ = dist p.1 q.1 := by rw [one_mul, dist_eq_norm]
      _ ≤ ε := h1

private lemma mem_localUnstableSet_linearHyperbolicModel_iff {r u : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {p q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)} :
    q ∈ localUnstableSet (linearHyperbolicModel r u) ε p ↔ q.1 = p.1 ∧ dist p.2 q.2 ≤ ε := by
  rw [mem_localUnstableSet_iff]
  have hdist : ∀ n : ℕ, dist (((linearHyperbolicModel r u) ^ (-(n : ℤ))) p)
      (((linearHyperbolicModel r u) ^ (-(n : ℤ))) q) =
      dist (((linearHyperbolicModel u r) ^ (n : ℤ)) (Prod.swap p))
        (((linearHyperbolicModel u r) ^ (n : ℤ)) (Prod.swap q)) := fun n ↦ by
    rw [linearHyperbolicModel_zpow_neg_natCast, linearHyperbolicModel_zpow_neg_natCast,
      linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast,
      Prod.dist_eq, Prod.dist_eq]
    exact max_comm _ _
  simp only [hdist, ← mem_localStableSet_iff, mem_localStableSet_linearHyperbolicModel_iff hε]
  rfl

/-- At every point `p` of `EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)`, the Euclidean
linear hyperbolic model `Dynamics.linearHyperbolicModel r u` admits a centered local product chart
of split `(r, u)` at scale `2` covering `Metric.ball p 1`. -/
theorem exists_isLocalProductChart_linearHyperbolicModel (r u : ℕ)
    (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
    ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) →
        EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u),
      IsLocalProductChart r u (linearHyperbolicModel r u) 2 h ∧
        h (0, 0) = p ∧ Metric.ball p 1 ⊆ Set.range h := by
  let e₁ := OpenPartialHomeomorph.univBall p.1 1
  let e₂ := OpenPartialHomeomorph.univBall p.2 1
  have he₁_open := e₁.isOpenEmbedding (OpenPartialHomeomorph.univBall_source p.1 1)
  have he₂_open := e₂.isOpenEmbedding (OpenPartialHomeomorph.univBall_source p.2 1)
  have he₁_range : Set.range e₁ = Metric.ball p.1 1 := by
    rw [← Set.image_univ, ← OpenPartialHomeomorph.univBall_source p.1 1,
      e₁.image_source_eq_target, OpenPartialHomeomorph.univBall_target p.1 zero_lt_one]
  have he₂_range : Set.range e₂ = Metric.ball p.2 1 := by
    rw [← Set.image_univ, ← OpenPartialHomeomorph.univBall_source p.2 1,
      e₂.image_source_eq_target, OpenPartialHomeomorph.univBall_target p.2 zero_lt_one]
  let h := Prod.map (⇑e₁) (⇑e₂)
  refine ⟨h, isLocalProductChart_iff.mpr ⟨he₁_open.prodMap he₂_open, fun a b ↦ ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · ext q; constructor
    · rintro ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at hb'; subst b'
      refine ⟨(mem_localStableSet_linearHyperbolicModel_iff (by norm_num)).mpr ⟨rfl, ?_⟩,
        ⟨(a', b), rfl⟩⟩
      have ha : e₁ a ∈ Metric.ball p.1 1 := he₁_range ▸ Set.mem_range_self a
      have ha' : e₁ a' ∈ Metric.ball p.1 1 := he₁_range ▸ Set.mem_range_self a'
      rw [Metric.mem_ball] at ha ha'
      change dist (e₁ a) (e₁ a') ≤ 2
      linarith [dist_triangle_right (e₁ a) (e₁ a') p.1]
    · rintro ⟨hqs, ⟨a', b'⟩, rfl⟩
      obtain ⟨hb_eq, -⟩ := (mem_localStableSet_linearHyperbolicModel_iff (by norm_num)).mp hqs
      exact ⟨(a', b'), ⟨Set.mem_univ _, he₂_open.injective hb_eq⟩, rfl⟩
  · ext q; constructor
    · rintro ⟨⟨a', b'⟩, ⟨ha', -⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at ha'; subst a'
      refine ⟨(mem_localUnstableSet_linearHyperbolicModel_iff (by norm_num)).mpr ⟨rfl, ?_⟩,
        ⟨(a, b'), rfl⟩⟩
      have hb : e₂ b ∈ Metric.ball p.2 1 := he₂_range ▸ Set.mem_range_self b
      have hb' : e₂ b' ∈ Metric.ball p.2 1 := he₂_range ▸ Set.mem_range_self b'
      rw [Metric.mem_ball] at hb hb'
      change dist (e₂ b) (e₂ b') ≤ 2
      linarith [dist_triangle_right (e₂ b) (e₂ b') p.2]
    · rintro ⟨hqu, ⟨a', b'⟩, rfl⟩
      obtain ⟨ha_eq, -⟩ := (mem_localUnstableSet_linearHyperbolicModel_iff (by norm_num)).mp hqu
      exact ⟨(a', b'), ⟨he₁_open.injective ha_eq, Set.mem_univ _⟩, rfl⟩
  · dsimp only [h, Prod.map, e₁, e₂]
    rw [OpenPartialHomeomorph.univBall_apply_zero, OpenPartialHomeomorph.univBall_apply_zero,
      Prod.mk.eta]
  · intro q hq
    rw [Metric.mem_ball, Prod.dist_eq] at hq
    have hq1 : q.1 ∈ Set.range e₁ := he₁_range.symm ▸ (lt_of_le_of_lt (le_max_left _ _) hq)
    have hq2 : q.2 ∈ Set.range e₂ := he₂_range.symm ▸ (lt_of_le_of_lt (le_max_right _ _) hq)
    obtain ⟨a, ha⟩ := hq1; obtain ⟨b, hb⟩ := hq2
    exact ⟨(a, b), Prod.ext ha hb⟩

/-- The Euclidean linear hyperbolic model `Dynamics.linearHyperbolicModel r u` satisfies uniform
local product structure of split `(r, u)` for all `r u : ℕ`. -/
theorem hasUniformLocalProductSplit_linearHyperbolicModel (r u : ℕ) :
    HasUniformLocalProductSplit r u (linearHyperbolicModel r u) := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, 2, by norm_num, 1, zero_lt_one,
    exists_isLocalProductChart_linearHyperbolicModel r u⟩
  rw [mem_localProductLocus_iff, hasLocalProductAt_iff]
  let φ := (Homeomorph.Set.univ
    (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u))).trans (Homeomorph.subRight x)
  have hφ : ∀ z, φ z = (z.val.1 - x.1, z.val.2 - x.2) := fun _ ↦ rfl
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, φ, by rw [hφ]; simp, fun z w ↦ ?_,
    fun q _ η hη ↦ ⟨η / 2, half_pos hη, fun z hz w hw ↦ ?_⟩⟩
  · rw [hφ z, hφ w, mem_stableSet_linearHyperbolicModel_iff,
      mem_unstableSet_linearHyperbolicModel_iff]
    exact ⟨fun h2 ↦ sub_left_injective h2, fun h1 ↦ sub_left_injective h1⟩
  · rw [hφ z, hφ w, mem_localStableSet_linearHyperbolicModel_iff hη.le,
      mem_localUnstableSet_linearHyperbolicModel_iff hη.le]
    rw [Metric.mem_ball] at hz hw
    have hzw : dist z.val w.val < η := by linarith [dist_triangle_right z.val w.val q]
    rw [Prod.dist_eq] at hzw
    exact ⟨fun h2 ↦ ⟨sub_left_injective h2, (le_max_left _ _).trans hzw.le⟩,
      fun h1 ↦ ⟨sub_left_injective h1, (le_max_right _ _).trans hzw.le⟩⟩

/-- Non-tautology witness: on any nontrivial connected metric space `M`, `Homeomorph.refl M` fails
uniform local product structure of every split `(r, u)`. -/
theorem not_hasUniformLocalProductSplit_refl {M : Type*} [MetricSpace M] [ConnectedSpace M]
    [Nontrivial M] (r u : ℕ) : ¬ HasUniformLocalProductSplit r u (Homeomorph.refl M) :=
  fun hf ↦ not_isTwoSidedExpansive_refl hf.isTwoSidedExpansive

private lemma hasLocalProductAt_of_homeomorph_compactSpace {M N : Type*}
    [PseudoMetricSpace M] [CompactSpace M] [PseudoMetricSpace N] [CompactSpace N]
    {r u : ℕ} {e : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N} (hconj : Function.Semiconj e f g)
    {x : M} (hx : HasLocalProductAt r u f x) : HasLocalProductAt r u g (e x) := by
  obtain ⟨U, hU, hxU, φ, hφ0, hglob, hloc⟩ := hx
  let V : Set N := e.symm ⁻¹' U
  have hexV : e x ∈ V := by change e.symm (e x) ∈ U; simpa only [e.symm_apply_apply] using hxU
  let eSub : ↥V ≃ₜ ↥U :=
    { toFun := fun z ↦ ⟨e.symm z.val, z.property⟩
      invFun := fun z ↦ ⟨e z.val, by
        change e.symm (e z.val) ∈ U; rw [e.symm_apply_apply]; exact z.property⟩
      left_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.val)
      right_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.val)
      continuous_toFun :=
        (e.symm.continuous.comp continuous_subtypeVal).subtype_mk fun z ↦ z.property
      continuous_invFun := (e.continuous.comp continuous_subtypeVal).subtype_mk fun z ↦ by
        change e.symm (e z.val) ∈ U; rw [e.symm_apply_apply]; exact z.property }
  have huc_e := CompactSpace.uniformContinuous_of_continuous e.continuous
  have huc_symm := CompactSpace.uniformContinuous_of_continuous e.symm.continuous
  have hsc : ∀ (m : ℤ) (y : N), e ((f ^ m) (e.symm y)) = (g ^ m) y := fun m y ↦ by
    have hz := semiconj_homeomorph_zpow (e := e.toEquiv) hconj m (e.symm y)
    change e ((f ^ m) (e.symm y)) = (g ^ m) (e (e.symm y)) at hz
    rwa [e.apply_symm_apply] at hz
  have htend_conj : ∀ {s : ℕ → ℤ} {a b : N},
      Filter.Tendsto (fun n ↦ dist ((f ^ s n) (e.symm a)) ((f ^ s n) (e.symm b)))
        Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ dist ((g ^ s n) a) ((g ^ s n) b)) Filter.atTop (nhds 0) :=
    fun {s a b} ht ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨α, hα_pos, hα⟩ := Metric.uniformContinuous_iff.mp huc_e ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht α hα_pos
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hlt := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt ⊢
      rw [← hsc (s n) a, ← hsc (s n) b]; exact hα hlt
  rw [hasLocalProductAt_iff]
  refine ⟨V, hU.preimage e.symm.continuous, hexV, eSub.trans φ, ?_, fun z w ↦ ?_,
    fun q hq η hη ↦ ?_⟩
  · change φ ⟨e.symm (e x), hexV⟩ = (0, 0)
    rw [show (⟨e.symm (e x), hexV⟩ : ↥U) = ⟨x, hxU⟩ from Subtype.ext (e.symm_apply_apply x), hφ0]
  · exact ⟨fun h2 ↦ mem_stableSet_iff.mpr
        (htend_conj (mem_stableSet_iff.mp ((hglob (eSub z) (eSub w)).1 h2))),
      fun h1 ↦ mem_unstableSet_iff.mpr
        (htend_conj (mem_unstableSet_iff.mp ((hglob (eSub z) (eSub w)).2 h1)))⟩
  · obtain ⟨α, hα_pos, hα⟩ := Metric.uniformContinuous_iff.mp huc_e η hη
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hloc (e.symm q) hq (α / 2) (half_pos hα_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc_symm δ₁ hδ₁_pos
    refine ⟨δ, hδ_pos, fun z hz w hw ↦ ⟨fun h2 ↦ mem_localStableSet_iff.mpr fun n ↦ ?_,
      fun h1 ↦ mem_localUnstableSet_iff.mpr fun n ↦ ?_⟩⟩
    · have hls := mem_localStableSet_iff.mp ((hδ₁ (eSub z) (hδ hz) (eSub w) (hδ hw)).1 h2) n
      rw [← hsc (n : ℤ) z.val, ← hsc (n : ℤ) w.val]
      exact (hα (lt_of_le_of_lt hls (half_lt_self hα_pos))).le
    · have hlu := mem_localUnstableSet_iff.mp ((hδ₁ (eSub z) (hδ hz) (eSub w) (hδ hw)).2 h1) n
      rw [← hsc (-(n : ℤ)) z.val, ← hsc (-(n : ℤ)) w.val]
      exact (hα (lt_of_le_of_lt hlu (half_lt_self hα_pos))).le

/-- Between compact pseudometric spaces, pointwise local product structure of split `(r, u)` is
invariant under topological conjugacy. -/
theorem hasLocalProductAt_iff_of_homeomorph_compactSpace {M N : Type*}
    [PseudoMetricSpace M] [CompactSpace M] [PseudoMetricSpace N] [CompactSpace N]
    {r u : ℕ} {e : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N} (hconj : Function.Semiconj e f g) (x : M) :
    HasLocalProductAt r u f x ↔ HasLocalProductAt r u g (e x) := by
  have hconj_symm : Function.Semiconj e.symm g f := fun y ↦
    e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])
  refine ⟨hasLocalProductAt_of_homeomorph_compactSpace hconj, fun hx ↦ ?_⟩
  simpa only [e.symm_apply_apply] using
    hasLocalProductAt_of_homeomorph_compactSpace hconj_symm hx

/-- Under a topological conjugacy `e : M ≃ₜ N` between compact pseudometric spaces, `e` maps
`Dynamics.localProductLocus r u f` onto `Dynamics.localProductLocus r u g`. -/
theorem image_localProductLocus_of_homeomorph_compactSpace {M N : Type*}
    [PseudoMetricSpace M] [CompactSpace M] [PseudoMetricSpace N] [CompactSpace N]
    (r u : ℕ) {e : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N} (hconj : Function.Semiconj e f g) :
    e '' localProductLocus r u f = localProductLocus r u g := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hasLocalProductAt_iff_of_homeomorph_compactSpace hconj x).mp hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rwa [mem_localProductLocus_iff, hasLocalProductAt_iff_of_homeomorph_compactSpace hconj,
      e.apply_symm_apply]

/-- Between compact metric spaces, uniform local product structure of split `(r, u)` is invariant
under topological conjugacy. -/
theorem hasUniformLocalProductSplit_iff_of_homeomorph_compactSpace {M N : Type*}
    [MetricSpace M] [CompactSpace M] [MetricSpace N] [CompactSpace N]
    {r u : ℕ} {e : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N} (hconj : Function.Semiconj e f g) :
    HasUniformLocalProductSplit r u f ↔ HasUniformLocalProductSplit r u g := by
  have himg := image_localProductLocus_of_homeomorph_compactSpace r u hconj
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · have hg_exp :=
      (isTwoSidedExpansive_iff_of_homeomorph_compactSpace hconj).mp hf.isTwoSidedExpansive
    rw [hg_exp.hasUniformLocalProductSplit_iff_localProductLocus_eq_univ, ← himg, hf.1,
      Set.image_univ, e.surjective.range_eq]
  · have hf_exp :=
      (isTwoSidedExpansive_iff_of_homeomorph_compactSpace hconj).mpr hg.isTwoSidedExpansive
    rw [hf_exp.hasUniformLocalProductSplit_iff_localProductLocus_eq_univ]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rw [mem_localProductLocus_iff, hasLocalProductAt_iff_of_homeomorph_compactSpace hconj x,
      ← mem_localProductLocus_iff, hg.1]
    exact Set.mem_univ (e x)

/-- Between compact metric spaces, uniform local product structure of index `r` in dimension `n` is
invariant under topological conjugacy. -/
theorem hasUniformLocalProductIndex_iff_of_homeomorph_compactSpace {M N : Type*}
    [MetricSpace M] [CompactSpace M] [MetricSpace N] [CompactSpace N]
    {n r : ℕ} {e : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N} (hconj : Function.Semiconj e f g) :
    HasUniformLocalProductIndex n r f ↔ HasUniformLocalProductIndex n r g :=
  and_congr_right' (hasUniformLocalProductSplit_iff_of_homeomorph_compactSpace hconj)

/-- Between compact metric spaces, `n`-dimensional uniform local product structure is invariant
under topological conjugacy. -/
theorem hasUniformLocalProduct_iff_of_homeomorph_compactSpace {M N : Type*}
    [MetricSpace M] [CompactSpace M] [MetricSpace N] [CompactSpace N]
    {n : ℕ} {e : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N} (hconj : Function.Semiconj e f g) :
    HasUniformLocalProduct n f ↔ HasUniformLocalProduct n g := by
  have hreg : localProductRegularLocus n f = Set.univ ↔
      localProductRegularLocus n g = Set.univ := by
    simp only [Set.eq_univ_iff_forall, mem_localProductRegularLocus_iff]
    exact ⟨fun hf y ↦ let ⟨r, hr, hxy⟩ := hf (e.symm y)
        ⟨r, hr, by rwa [← e.apply_symm_apply y,
          ← hasLocalProductAt_iff_of_homeomorph_compactSpace hconj]⟩,
      fun hg x ↦ let ⟨r, hr, hxy⟩ := hg (e x)
        ⟨r, hr, (hasLocalProductAt_iff_of_homeomorph_compactSpace hconj x).mpr hxy⟩⟩
  have hanosov : (IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f) ↔
      (IsTwoSidedExpansive g ∧ HasCanonicalCoordinates g) := by
    rw [← isTopologicalAnosov_iff_hasCanonicalCoordinates,
      ← isTopologicalAnosov_iff_hasCanonicalCoordinates]
    exact isTopologicalAnosov_iff_of_homeomorph_compactSpace hconj
  exact and_congr hreg hanosov

end ModelAndConjugacy

/-! ### Openness, Brouwer index disjointness, clopen index constancy, and boundary-index vacuity -/

section IndexConstancyAndVacuity

/-- For every `r u : ℕ` and every homeomorphism `f : M ≃ₜ M` of a pseudometric space, the pointwise
local-product locus `Dynamics.localProductLocus r u f` is open in `M`. -/
theorem isOpen_localProductLocus {M : Type*} [PseudoMetricSpace M] (r u : ℕ) (f : M ≃ₜ M) :
    IsOpen (localProductLocus r u f) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, hU, hxU, φ, -, hglob, hloc⟩
  refine ⟨U, fun y hyU ↦ ?_, hU, hxU⟩
  rw [mem_localProductLocus_iff, hasLocalProductAt_iff]
  let ψ := φ.trans (Homeomorph.subRight (φ ⟨y, hyU⟩))
  have hψ : ∀ z, ψ z = ((φ z).1 - (φ ⟨y, hyU⟩).1, (φ z).2 - (φ ⟨y, hyU⟩).2) := fun _ ↦ rfl
  refine ⟨U, hU, hyU, ψ, by rw [hψ]; simp, fun z w ↦ ?_, fun q hq η hη ↦ ?_⟩
  · rw [hψ z, hψ w]
    exact ⟨fun h2 ↦ (hglob z w).1 (sub_left_injective h2),
      fun h1 ↦ (hglob z w).2 (sub_left_injective h1)⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := hloc q hq η hη
    refine ⟨δ, hδ_pos, fun z hz w hw ↦ ?_⟩
    rw [hψ z, hψ w]
    exact ⟨fun h2 ↦ (hδ z hz w hw).1 (sub_left_injective h2),
      fun h1 ↦ (hδ z hz w hw).2 (sub_left_injective h1)⟩

/-- For every `n r : ℕ`, the index-`r` local-product locus `Dynamics.localProductIndexLocus n r f`
is open in `M`. -/
theorem isOpen_localProductIndexLocus {M : Type*} [PseudoMetricSpace M] (n r : ℕ) (f : M ≃ₜ M) :
    IsOpen (localProductIndexLocus n r f) := by
  by_cases hr : r ≤ n
  · rw [show localProductIndexLocus n r f = localProductLocus r (n - r) f by ext; simp [hr]]
    exact isOpen_localProductLocus r (n - r) f
  · rw [show localProductIndexLocus n r f = ∅ by ext; simp [hr]]
    exact isOpen_empty

/-- For every `n : ℕ`, the `n`-dimensional local-product regular locus
`Dynamics.localProductRegularLocus n f` is open in `M`. -/
theorem isOpen_localProductRegularLocus {M : Type*} [PseudoMetricSpace M] (n : ℕ) (f : M ≃ₜ M) :
    IsOpen (localProductRegularLocus n f) := by
  rw [localProductRegularLocus_def]
  exact isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ isOpen_localProductIndexLocus n r f

/-- For every `n : ℕ`, the `n`-dimensional local-product singular set
`Dynamics.localProductSingularSet n f` is closed in `M`. -/
theorem isClosed_localProductSingularSet {M : Type*} [PseudoMetricSpace M] (n : ℕ) (f : M ≃ₜ M) :
    IsClosed (localProductSingularSet n f) :=
  (isOpen_localProductRegularLocus n f).isClosed_compl

private lemma le_of_hasLocalProductAt_both {M : Type*} [PseudoMetricSpace M]
    {r₁ u₁ r₂ u₂ : ℕ} {c : ℝ} {f : M ≃ₜ M} (hfc : IsTwoSidedExpansiveWith c f) {x : M}
    (hx₁ : HasLocalProductAt r₁ u₁ f x) (hx₂ : HasLocalProductAt r₂ u₂ f x) : r₁ ≤ r₂ := by
  have hε_pos : 0 < c / 2 := half_pos hfc.1
  have h2ε : 2 * (c / 2) ≤ c := by linarith
  obtain ⟨U₁, hU₁, φ₁, ρ₁, hρ₁_pos, ⟨hxU₁, hφ₁0⟩, hslice₁⟩ :=
    exists_local_box_chart_at_point hfc hε_pos h2ε hx₁
  obtain ⟨U₂, hU₂, φ₂, ρ₂, hρ₂_pos, ⟨hxU₂, hφ₂0⟩, hslice₂⟩ :=
    exists_local_box_chart_at_point hfc hε_pos h2ε hx₂
  have h0₁ : (φ₁ ⟨x, hxU₁⟩).1 ∈ Metric.ball 0 (ρ₁ / 2) ∧
      (φ₁ ⟨x, hxU₁⟩).2 ∈ Metric.ball 0 (ρ₁ / 2) := by
    rw [hφ₁0]; exact ⟨Metric.mem_ball_self (half_pos hρ₁_pos),
      Metric.mem_ball_self (half_pos hρ₁_pos)⟩
  have h0₂ : (φ₂ ⟨x, hxU₂⟩).1 ∈ Metric.ball 0 (ρ₂ / 2) ∧
      (φ₂ ⟨x, hxU₂⟩).2 ∈ Metric.ball 0 (ρ₂ / 2) := by
    rw [hφ₂0]; exact ⟨Metric.mem_ball_self (half_pos hρ₂_pos),
      Metric.mem_ball_self (half_pos hρ₂_pos)⟩
  obtain ⟨h₁, hh₁, hh₁0, -⟩ := exists_centered_chart_in_box hU₁ hρ₁_pos hslice₁ h0₁.1 h0₁.2
  obtain ⟨h₂, hh₂, hh₂0, -⟩ := exists_centered_chart_in_box hU₂ hρ₂_pos hslice₂ h0₂.1 h0₂.2
  rw [isLocalProductChart_iff] at hh₁ hh₂
  obtain ⟨hopen₁, hslices₁⟩ := hh₁
  obtain ⟨hopen₂, hslices₂⟩ := hh₂
  let ι₁ : EuclideanSpace ℝ (Fin r₁) →
      EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin u₁) := fun a ↦ (a, 0)
  have hι₁_cont : Continuous ι₁ :=
    continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin u₁))))
  have hι₁_emb : Topology.IsEmbedding ι₁ :=
    Topology.IsEmbedding.of_comp hι₁_cont continuous_fst Topology.IsEmbedding.id
  let s₁ : EuclideanSpace ℝ (Fin r₁) → M := h₁ ∘ ι₁
  have hs₁_cont : Continuous s₁ := hopen₁.continuous.comp hι₁_cont
  let W : Set (EuclideanSpace ℝ (Fin r₁)) := s₁ ⁻¹' Set.range h₂
  have _ : Nonempty ↥W := ⟨⟨0, by
    rw [Set.mem_preimage]; dsimp only [s₁, Function.comp_apply, ι₁]; rw [hh₁0]
    exact ⟨(0, 0), hh₂0⟩⟩⟩
  have hg₁_open : Topology.IsOpenEmbedding (Subtype.val : ↥W → EuclideanSpace ℝ (Fin r₁)) :=
    (hopen₂.isOpen_range.preimage hs₁_cont).isOpenEmbedding_subtypeVal
  let e₂ : Set.range h₂ ≃ₜ EuclideanSpace ℝ (Fin r₂) × EuclideanSpace ℝ (Fin u₂) :=
    hopen₂.isEmbedding.toHomeomorph.symm
  let s₁Sub : ↥W → Set.range h₂ := fun w ↦ ⟨s₁ w.val, w.property⟩
  have hs₁Sub_cont : Continuous s₁Sub :=
    (hs₁_cont.comp continuous_subtypeVal).subtype_mk fun w ↦ w.property
  have hs₁_sub : Topology.IsEmbedding s₁Sub :=
    Topology.IsEmbedding.of_comp hs₁Sub_cont continuous_subtypeVal
      ((hopen₁.isEmbedding.comp hι₁_emb).comp hg₁_open.isEmbedding)
  have hsnd0 : ∀ v : ↥W, (e₂ (s₁Sub v)).2 = 0 := fun v ↦ by
    have hv1 : s₁ v.val ∈ h₁ '' (Set.univ ×ˢ {(0 : EuclideanSpace ℝ (Fin u₁))}) :=
      ⟨(v.val, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
    rw [(hslices₁ 0 0).1, hh₁0, ← hh₂0] at hv1
    have hv2 : s₁ v.val ∈ localStableSet f (c / 2) (h₂ (0, 0)) ∩ Set.range h₂ :=
      ⟨hv1.1, v.property⟩
    rw [← (hslices₂ 0 0).1] at hv2
    obtain ⟨⟨a', b'⟩, ⟨-, hb'⟩, ha'eq⟩ := hv2
    simp only [Set.mem_singleton_iff] at hb'
    have hsub : s₁Sub v = ⟨h₂ (a', 0), ⟨(a', 0), rfl⟩⟩ := Subtype.ext (hb' ▸ ha'eq.symm)
    have he₂_app : e₂ ⟨h₂ (a', 0), ⟨(a', 0), rfl⟩⟩ = (a', 0) :=
      hopen₂.isEmbedding.toHomeomorph.symm_apply_apply (a', 0)
    rw [hsub, he₂_app]
  let f₁ : ↥W → EuclideanSpace ℝ (Fin r₂) := fun w ↦ (e₂ (s₁Sub w)).1
  let ι₂ : EuclideanSpace ℝ (Fin r₂) →
      EuclideanSpace ℝ (Fin r₂) × EuclideanSpace ℝ (Fin u₂) := fun a ↦ (a, 0)
  have hι₂_cont : Continuous ι₂ :=
    continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin u₂))))
  have hf₁_emb : Topology.IsEmbedding f₁ := by
    have hcomp_eq : ι₂ ∘ f₁ = e₂ ∘ s₁Sub := funext fun w ↦ Prod.ext rfl (hsnd0 w).symm
    refine Topology.IsEmbedding.of_comp (continuous_fst.comp (e₂.continuous.comp hs₁Sub_cont))
      hι₂_cont ?_
    rw [hcomp_eq]; exact e₂.isEmbedding.comp hs₁_sub
  simpa only [finrank_euclideanSpace_fin] using hg₁_open.finrank_le_of_isEmbedding hf₁_emb

/-- **Brouwer Index Uniqueness**: for a two-sided expansive homeomorphism `f` on a pseudometric
space, the index loci `Dynamics.localProductIndexLocus n r f` (`r ≤ n`) are pairwise disjoint. -/
theorem IsTwoSidedExpansive.eq_of_mem_localProductIndexLocus {M : Type*} [PseudoMetricSpace M]
    {n r₁ r₂ : ℕ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) {x : M}
    (hx : x ∈ localProductIndexLocus n r₁ f ∩ localProductIndexLocus n r₂ f) : r₁ = r₂ := by
  obtain ⟨c, hfc⟩ := hf
  exact le_antisymm (le_of_hasLocalProductAt_both hfc hx.1.2 hx.2.2)
    (le_of_hasLocalProductAt_both hfc hx.2.2 hx.1.2)

private lemma exists_pos_dist_of_disjoint_isCompact {M : Type*} [PseudoMetricSpace M]
    {A B : Set M} (hA : IsCompact A) (hB : IsClosed B) (hdisj : Disjoint A B) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y := by
  by_contra! hcontra
  choose xSeq hxA ySeq hyB hlt using fun m : ℕ ↦ hcontra (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨x₀, hx₀A, φ, hφ_mono, hφ_tend⟩ := hA.tendsto_subseq hxA
  have hy_tend : Filter.Tendsto (ySeq ∘ φ) Filter.atTop (nhds x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim0 : Filter.Tendsto (fun k : ℕ ↦ dist (xSeq (φ k)) x₀ + 1 / ((φ k : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ dist (xSeq (φ k)) x₀) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hφ_tend
      have h2 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa only [add_zero] using h1.add h2
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hlim0
    have hk := hlt (φ k)
    change dist (ySeq (φ k)) x₀ ≤ dist (xSeq (φ k)) x₀ + 1 / ((φ k : ℝ) + 1)
    linarith [dist_triangle_left (ySeq (φ k)) x₀ (xSeq (φ k))]
  exact Set.disjoint_left.mp hdisj hx₀A (hB.mem_of_tendsto hy_tend
    (Filter.Eventually.of_forall fun k ↦ hyB (φ k)))

private lemma isClopen_localProductIndexLocus_of_regular_univ {M : Type*} [PseudoMetricSpace M]
    {n : ℕ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f)
    (hreg : localProductRegularLocus n f = Set.univ) (r : ℕ) :
    IsClopen (localProductIndexLocus n r f) := by
  refine ⟨?_, isOpen_localProductIndexLocus n r f⟩
  rw [← isOpen_compl_iff]
  have hcompl : (localProductIndexLocus n r f)ᶜ =
      ⋃ s ∈ (Finset.range (n + 1)).erase r, localProductIndexLocus n s f := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_range]
    refine ⟨fun hx_not ↦ ?_, ?_⟩
    swap
    · rintro ⟨s, ⟨hne, -⟩, hxs⟩ hxr
      exact hne (hf.eq_of_mem_localProductIndexLocus ⟨hxs, hxr⟩)
    have hx_reg : x ∈ localProductRegularLocus n f := by rw [hreg]; exact Set.mem_univ x
    obtain ⟨s, hs_le, hxs⟩ := mem_localProductRegularLocus_iff.mp hx_reg
    exact ⟨s, ⟨fun hsr ↦ hx_not (hsr ▸ ⟨hs_le, hxs⟩), Nat.lt_succ_of_le hs_le⟩, ⟨hs_le, hxs⟩⟩
  rw [hcompl]
  exact isOpen_biUnion fun s _ ↦ isOpen_localProductIndexLocus n s f

/-- On a compact space, a two-sided expansive homeomorphism `f` has `n`-dimensional uniform local
product structure if and only if its singular set `Dynamics.localProductSingularSet n f` is
empty. -/
theorem IsTwoSidedExpansive.hasUniformLocalProduct_iff_localProductSingularSet_eq_empty {M : Type*}
    [PseudoMetricSpace M] [CompactSpace M] {n : ℕ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    HasUniformLocalProduct n f ↔ localProductSingularSet n f = ∅ := by
  rw [localProductSingularSet_eq_empty_iff]
  refine ⟨fun h ↦ h.1, fun hreg ↦ ⟨hreg, hf, ?_⟩⟩
  obtain ⟨c, hfc⟩ := hf
  rw [hasCanonicalCoordinates_iff]
  intro η hη
  have hclopen := isClopen_localProductIndexLocus_of_regular_univ ⟨c, hfc⟩ hreg
  have hex_r : ∀ r : Fin (n + 1), ∃ δ > 0,
      (∀ x ∈ localProductIndexLocus n r.val f, ∀ y ∈ localProductIndexLocus n r.val f,
        dist x y < δ → (localStableSet f η x ∩ localUnstableSet f η y).Nonempty) ∧
      ∀ x ∈ localProductIndexLocus n r.val f, ∀ y ∈ (localProductIndexLocus n r.val f)ᶜ,
        δ ≤ dist x y := fun r ↦ by
    have hK : IsCompact (localProductIndexLocus n r.val f) := (hclopen r.val).1.isCompact
    obtain ⟨δ₁, hδ₁_pos, hcc⟩ := exists_canonicalCoordinates_on_subset_of_localProductLocus hfc hK
      (fun _ hx ↦ hx.2) hη
    obtain ⟨δ₂, hδ₂_pos, hsep⟩ := exists_pos_dist_of_disjoint_isCompact hK
      (hclopen r.val).2.isClosed_compl disjoint_compl_right
    exact ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx y hy hxy ↦
      hcc x hx y hy (hxy.trans_le (min_le_left δ₁ δ₂)), fun x hx y hy ↦
      (min_le_right δ₁ δ₂).trans (hsep x hx y hy)⟩
  choose δ_fn hδ_pos hδ_cc hδ_sep using hex_r
  let δ : ℝ := (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty δ_fn
  refine ⟨δ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hδ_pos r, fun x y hxy ↦ ?_⟩
  have hx_reg : x ∈ localProductRegularLocus n f := by rw [hreg]; exact Set.mem_univ x
  obtain ⟨r, hr_le, hxr⟩ := mem_localProductRegularLocus_iff.mp hx_reg
  let rFin : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le hr_le⟩
  have hδ_le : δ ≤ δ_fn rFin := Finset.inf'_le δ_fn (Finset.mem_univ rFin)
  have hx_mem : x ∈ localProductIndexLocus n rFin.val f := ⟨hr_le, hxr⟩
  have hy_mem : y ∈ localProductIndexLocus n rFin.val f := by
    by_contra hy_not; linarith [hδ_sep rFin x hx_mem y hy_not]
  exact hδ_cc rFin x hx_mem y hy_mem (hxy.trans_le hδ_le)

/-- **Connected Index Constancy**: on a compact connected space, if `f` has `n`-dimensional uniform
local product structure, then some constant index `r ≤ n` satisfies
`Dynamics.localProductIndexLocus n r f = Set.univ` and
`Dynamics.HasUniformLocalProductIndex n r f`. -/
theorem HasUniformLocalProduct.exists_hasUniformLocalProductIndex_of_connectedSpace {M : Type*}
    [PseudoMetricSpace M] [CompactSpace M] [ConnectedSpace M] {n : ℕ} {f : M ≃ₜ M}
    (hf : HasUniformLocalProduct n f) :
    ∃ r ≤ n, localProductIndexLocus n r f = Set.univ ∧ HasUniformLocalProductIndex n r f := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hx₀ : x₀ ∈ localProductRegularLocus n f := by rw [hf.1]; exact Set.mem_univ x₀
  obtain ⟨r, hr_le, hxr⟩ := mem_localProductRegularLocus_iff.mp hx₀
  have hclopen := isClopen_localProductIndexLocus_of_regular_univ hf.2.1 hf.1 r
  have huniv : localProductIndexLocus n r f = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left fun hempty ↦
      Set.eq_empty_iff_forall_notMem.mp hempty x₀ ⟨hr_le, hxr⟩
  have hlps_univ : localProductLocus r (n - r) f = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (mem_localProductIndexLocus_iff.mp (huniv ▸ Set.mem_univ x)).2
  exact ⟨r, hr_le, huniv, hr_le,
    (hf.2.1.hasUniformLocalProductSplit_iff_localProductLocus_eq_univ).mpr hlps_univ⟩

/-- **Boundary-Index Vacuity (Left)**: on a nonempty compact metric space, no homeomorphism
`f : M ≃ₜ M` satisfies uniform local product structure of split `(0, n)` for `1 ≤ n`. -/
theorem not_hasUniformLocalProductSplit_zero_left {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {n : ℕ} (hn : 1 ≤ n) (f : M ≃ₜ M) : ¬ HasUniformLocalProductSplit 0 n f := by
  intro hf
  obtain ⟨c, hfc⟩ := hf.isTwoSidedExpansive
  obtain ⟨ε, ⟨-, hε_le⟩, r₀, hr₀_pos, hcharts⟩ :=
    (hfc.hasUniformLocalProductSplit_iff_exists_charts).mp hf
  have hball_unstable : ∀ z : M, Metric.ball z r₀ ⊆ localUnstableSet f ε z := fun z y hy ↦ by
    obtain ⟨h, hh, hh0, hball⟩ := hcharts z
    rw [isLocalProductChart_iff] at hh
    obtain ⟨⟨a, b⟩, rfl⟩ := hball hy
    have hmem : h (a, b) ∈ h '' ({(0 : EuclideanSpace ℝ (Fin 0))} ×ˢ Set.univ) :=
      ⟨(a, b), ⟨Subsingleton.elim a 0, Set.mem_univ b⟩, rfl⟩
    rw [(hh.2 0 0).2, hh0] at hmem; exact hmem.1
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z : M ↦ Metric.ball z r₀)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr₀_pos⟩)
  let K : ℕ := F.card
  obtain ⟨z₁⟩ := ‹Nonempty M›
  obtain ⟨hz₁, hh₁, -, -⟩ := hcharts z₁
  rw [isLocalProductChart_iff] at hh₁
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h0) ⟨0, hn⟩)
  let pPt : Fin (K + 1) → M := fun i ↦ hz₁ (0, (i.val : ℝ) • e₀)
  have hpPt_inj : Function.Injective pPt := fun i j hij ↦ by
    have hsub : ((i.val : ℝ) - (j.val : ℝ)) • e₀ = 0 := by
      rw [sub_smul, sub_eq_zero]; exact (Prod.mk.inj (hh₁.1.injective hij)).2
    rcases smul_eq_zero.mp hsub with hscalar | he0
    · exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp hscalar))
    · exact (he₀_ne he0).elim
  classical
  let pairs := ((Finset.univ : Finset (Fin (K + 1))) ×ˢ Finset.univ).filter fun q ↦ q.1 ≠ q.2
  have hK_pos : 1 < K + 1 := by
    have hK1 : 1 ≤ K := by
      by_contra hK0
      have hx₀ := hF (Set.mem_univ z₁)
      simp [Finset.card_eq_zero.mp (by omega : F.card = 0)] at hx₀
    omega
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, Nat.zero_lt_succ K⟩, ⟨1, hK_pos⟩), by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]; omega⟩
  let dMin : ℝ := pairs.inf' hpairs_ne fun q ↦ dist (pPt q.1) (pPt q.2)
  have hdMin_pos : 0 < dMin := (Finset.lt_inf'_iff hpairs_ne).mpr fun q hq ↦
    dist_pos.mpr fun heq ↦ (Finset.mem_filter.mp hq).2 (hpPt_inj heq)
  let η : ℝ := dMin / 3
  obtain ⟨N, hN⟩ := hfc.exists_uniform_plaque_contraction (by linarith [hfc.1] : ε ≤ c)
    (by dsimp [η]; linarith : 0 < η)
  have hcov_η : ∀ x : M, ∃ z ∈ F, x ∈ Metric.ball ((f ^ (-(N : ℤ))) z) η := fun x ↦ by
    have hmem := hF (Set.mem_univ ((f ^ (N : ℤ)) x))
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨z, hzF, hxz⟩ := hmem
    have hcontr := (hN N le_rfl z).2 ((f ^ (N : ℤ)) x) (hball_unstable z hxz)
    rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Homeomorph.one_apply] at hcontr
    exact ⟨z, hzF, Metric.mem_ball.mpr hcontr⟩
  choose zFn hzFn_mem hzFn_ball using fun i : Fin (K + 1) ↦ hcov_η (pPt i)
  have hcard_lt : Fintype.card F < Fintype.card (Fin (K + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact Nat.lt_succ_self K
  obtain ⟨i, j, hij, hassign_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i ↦ (⟨zFn i, hzFn_mem i⟩ : F)) hcard_lt
  have hz_eq : zFn i = zFn j := congrArg Subtype.val hassign_eq
  have hbi := hzFn_ball i
  have hbj := hzFn_ball j
  rw [hz_eq, Metric.mem_ball] at hbi
  rw [Metric.mem_ball] at hbj
  have hd_ge : dMin ≤ dist (pPt i) (pPt j) := Finset.inf'_le
    (fun q : Fin (K + 1) × Fin (K + 1) ↦ dist (pPt q.1) (pPt q.2))
    (show (i, j) ∈ pairs from
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩)
  dsimp only [η] at hbi hbj
  linarith [dist_triangle_right (pPt i) (pPt j) ((f ^ (-(N : ℤ))) (zFn j))]

/-- **Boundary-Index Vacuity (Right)**: on a nonempty compact metric space, no homeomorphism
`f : M ≃ₜ M` satisfies uniform local product structure of split `(n, 0)` for `1 ≤ n`. -/
theorem not_hasUniformLocalProductSplit_zero_right {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {n : ℕ} (hn : 1 ≤ n) (f : M ≃ₜ M) : ¬ HasUniformLocalProductSplit n 0 f :=
  fun hf ↦ not_hasUniformLocalProductSplit_zero_left hn f.symm hf.symm

/-- On a nonempty compact metric space, no homeomorphism satisfies uniform local product structure
of index `0` in dimension `n ≥ 1`. -/
theorem not_hasUniformLocalProductIndex_zero {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {n : ℕ} (hn : 1 ≤ n) (f : M ≃ₜ M) : ¬ HasUniformLocalProductIndex n 0 f := by
  rintro ⟨-, hf⟩; rw [Nat.sub_zero] at hf
  exact not_hasUniformLocalProductSplit_zero_left hn f hf

/-- On a nonempty compact metric space, no homeomorphism satisfies uniform local product structure
of index `n` in dimension `n ≥ 1`. -/
theorem not_hasUniformLocalProductIndex_self {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {n : ℕ} (hn : 1 ≤ n) (f : M ≃ₜ M) : ¬ HasUniformLocalProductIndex n n f := by
  rintro ⟨-, hf⟩; rw [Nat.sub_self] at hf
  exact not_hasUniformLocalProductSplit_zero_right hn f hf

end IndexConstancyAndVacuity

end Dynamics
