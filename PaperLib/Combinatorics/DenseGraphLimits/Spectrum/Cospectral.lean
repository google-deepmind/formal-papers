module

public import PaperLib.Combinatorics.DenseGraphLimits.Spectrum.ParsevalCycle
public import TauCeti.Combinatorics.DenseGraphLimits.Counting

/-!
# Graphon Cospectrality and Spectral Equivalences

Two graphons $U \colon \Omega_1^2 \to [0, 1]$ and $W \colon \Omega_2^2 \to [0, 1]$ on arbitrary
probability spaces $(\Omega_1, \mu_1)$ and $(\Omega_2, \mu_2)$ (without separability, standard
Borel, or atomlessness assumptions) are **cospectral** (`DenseGraphLimits.AreCospectral U W`) if
their cycle homomorphism densities $t(C_k, U) = t(C_k, W)$ coincide for every $k \ge 3$.

Via the spectral moment expansion $t(C_k, W) = \sum_{r \in \mathbb{R}} \mathrm{mult}_W(r)\,r^k$,
this module establishes an unconditional five-way equivalence (`cospectral_tfae`) among:
1. $t(C_k, U) = t(C_k, W)$ for all $k > 3$ (recovering triangle equality $k = 3$ automatically),
2. `AreCospectral U W` ($t(C_k, U) = t(C_k, W)$ for all $k \ge 3$),
3. equality $t(C_k, U) = t(C_k, W)$ for infinitely many odd $k$ and infinitely many even $k$
   (`specMult_eq_of_infinite_odd_even_cycle`),
4. equality of nonzero spectral multiplicity functions
   `U.toSymmKernel.specMult = W.toSymmKernel.specMult`, and
5. existence of a linear isometric equivalence
   $(\ker T_W)^\perp \simeq_{\mathrm{li}} (\ker T_U)^\perp$ intertwining the integral operators
   (`exists_ker_orth_linearIsometryEquiv_of_specMult_eq`,
   `specMult_eq_of_ker_orth_linearIsometryEquiv_conj`).

Consequently, cospectral graphons share the same squared $L^2$ norm (`AreCospectral.l2sq_eq`).
When $\ker T_W$ and $\ker T_U$ are linearly isometric, orthogonal-projection gluing via
`Submodule.starProjection` and `Submodule.orthogonalProjectionOnto` upgrades orthogonal-complement
intertwining to a full-space unitary equivalence $L^2(\mu_2) \simeq_{\mathrm{li}} L^2(\mu_1)$
(`cospectral_iff_unitary_conj_of_ker_iso`).

Concrete benchmark witnesses establish cross-carrier cospectrality for constant half-density
graphons and for $K_2$ across `Fin 2` and $[0, 1]$, non-cospectrality for $(W_0, W_{1/2})$ and
$(W_{1/2}, W_{K_2})$, sharpness of requiring both odd and even cycles via $(W_0, W_{K_2})$, and
sharpness of the kernel-isometry hypothesis in `cospectral_iff_unitary_conj_of_ker_iso` via $K_2$
on `Fin 2` versus $[0, 1]$.

## Main declarations

- `TauCeti.DenseGraphLimits.SymmKernel.integralCLM_mem_ker_orthogonal`: range of $T_K$ lies in
  $(\ker T_K)^\perp$.
- `DenseGraphLimits.AreCospectral`, `DenseGraphLimits.areCospectral_def`,
  `DenseGraphLimits.areCospectral_iff`, `DenseGraphLimits.AreCospectral.homDensity_cycleGraph_eq`,
  `DenseGraphLimits.AreCospectral.refl`, `DenseGraphLimits.AreCospectral.symm`,
  `DenseGraphLimits.AreCospectral.trans`, `DenseGraphLimits.areCospectral_comm`,
  `DenseGraphLimits.areCospectral_of_cutDist_eq_zero`, `DenseGraphLimits.areCospectral_comap`:
  graphon cospectrality, equivalence laws, and cut-distance / pullback invariance.
- `DenseGraphLimits.specMult_eq_of_infinite_odd_even_cycle`,
  `DenseGraphLimits.exists_ker_orth_linearIsometryEquiv_of_specMult_eq`,
  `DenseGraphLimits.specMult_eq_of_ker_orth_linearIsometryEquiv_conj`,
  `DenseGraphLimits.cospectral_tfae`, `DenseGraphLimits.areCospectral_iff_specMult_eq`,
  `DenseGraphLimits.areCospectral_iff_forall_gt_three`,
  `DenseGraphLimits.AreCospectral.specMult_eq`,
  `DenseGraphLimits.AreCospectral.l2sq_eq`, `DenseGraphLimits.areCospectral_of_unitary_conj`,
  `DenseGraphLimits.cospectral_iff_unitary_conj_of_ker_iso`: asymptotic odd/even cycle
  determination, orthogonal-complement and full-space unitary intertwining, $L^2$-norm invariance,
  and the unconditional five-way equivalence.
- `DenseGraphLimits.areCospectral_const_half`,
  `DenseGraphLimits.areCospectral_finiteGraphGraphonOnFin_top_two`,
  `DenseGraphLimits.not_areCospectral_const_zero_const_half`,
  `DenseGraphLimits.not_areCospectral_const_half_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.infinite_odd_cycle_and_not_areCospectral_top_two`,
  `DenseGraphLimits.areCospectral_and_not_unitary_conj_top_two`: concrete positive, negative,
  parity-sharpness, and kernel-isometry-sharpness witnesses.

## References

* Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu, *On cospectral graphons*, arXiv:2411.13229
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory

open scoped InnerProductSpace unitInterval

namespace TauCeti.DenseGraphLimits.SymmKernel

section KerOrthogonal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Self-adjointness of `K.integralCLM` ensures that its range lies in the orthogonal complement of
its kernel. -/
theorem integralCLM_mem_ker_orthogonal (K : SymmKernel Ω μ) (u : Lp ℝ 2 μ) :
    K.integralCLM u ∈ (LinearMap.ker (K.integralCLM : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hw0 : K.integralCLM w = 0 := LinearMap.mem_ker.1 hw
  have hsymm : ⟪K.integralCLM w, u⟫_ℝ = ⟪w, K.integralCLM u⟫_ℝ :=
    K.isSelfAdjoint_integralCLM.isSymmetric w u
  rw [← hsymm, hw0, inner_zero_left]

end KerOrthogonal

end TauCeti.DenseGraphLimits.SymmKernel

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

/-! ### 1. Graphon cospectrality and basic properties -/

section BasicCospectral

variable {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]

/-- Two graphons $U$ and $W$ (possibly on distinct probability spaces) are **cospectral** if they
have identical cycle homomorphism densities $t(C_k, U) = t(C_k, W)$ for every $k \ge 3$. -/
def AreCospectral (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W

/-- Definitional unfolding of `TauCeti.DenseGraphLimits.AreCospectral`. -/
theorem areCospectral_def (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    AreCospectral U W ↔
      ∀ k : ℕ, 3 ≤ k →
        homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W := by
  rw [AreCospectral]

@[simp, grind =]
theorem areCospectral_iff (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    AreCospectral U W ↔
      ∀ k : ℕ, 3 ≤ k →
        homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W :=
  areCospectral_def U W

/-- Eliminator extracting equality of $k$-cycle homomorphism densities ($k \ge 3$) from
`AreCospectral`. -/
theorem AreCospectral.homDensity_cycleGraph_eq {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : AreCospectral U W) {k : ℕ} (hk : 3 ≤ k) :
    homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W :=
  (areCospectral_def U W).1 h k hk

/-- Graphon cospectrality is reflexive. -/
@[refl]
theorem AreCospectral.refl (U : Graphon Ω₁ μ₁) : AreCospectral U U :=
  (areCospectral_def U U).2 fun _ _ ↦ rfl

/-- Graphon cospectrality is symmetric across arbitrary probability carriers. -/
@[symm]
theorem AreCospectral.symm {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : AreCospectral U W) :
    AreCospectral W U :=
  (areCospectral_def W U).2 fun _ hk ↦ (h.homDensity_cycleGraph_eq hk).symm

/-- Graphon cospectrality is transitive across arbitrary probability carriers. -/
@[trans]
theorem AreCospectral.trans {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} {Z : Graphon Ω₃ μ₃}
    (hUW : AreCospectral U W) (hWZ : AreCospectral W Z) : AreCospectral U Z :=
  (areCospectral_def U Z).2 fun _ hk ↦
    (hUW.homDensity_cycleGraph_eq hk).trans (hWZ.homDensity_cycleGraph_eq hk)

/-- Symmetry equivalence for `AreCospectral`. -/
theorem areCospectral_comm (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    AreCospectral U W ↔ AreCospectral W U :=
  ⟨AreCospectral.symm, AreCospectral.symm⟩

/-- Graphons at cut distance zero are cospectral. -/
theorem areCospectral_of_cutDist_eq_zero {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : cutDist U W = 0) : AreCospectral U W := by
  rw [areCospectral_def]
  intro k _
  have hle := abs_homDensity_sub_le_cutDist (SimpleGraph.cycleGraph k) U W
  rw [h, mul_zero] at hle
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _)))

/-- Pulling a graphon back along a measure-preserving map produces a cospectral graphon. -/
theorem areCospectral_comap (W : Graphon Ω₁ μ₁) {f : Ω₂ → Ω₁} (hf : MeasurePreserving f μ₂ μ₁) :
    AreCospectral (W.comap f hf.measurable μ₂) W :=
  (areCospectral_def _ W).2 fun k _ ↦ homDensity_comap (SimpleGraph.cycleGraph k) W hf

end BasicCospectral

/-! ### 2. Spectral determination from infinitely many odd and even cycles -/

section SpectralDetermination

private theorem abs_tsum_specMult_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (K : SymmKernel Ω μ) {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 2 ≤ k) :
    |∑' r : {r : ℝ // |r| ≤ c}, (K.specMult r.val : ℝ) * r.val ^ k| ≤ l2sq μ K * c ^ (k - 2) := by
  have hsum_sq : Summable (fun r : {r : ℝ // |r| ≤ c} ↦ (K.specMult r.val : ℝ) * r.val ^ 2) :=
    (K.summable_specMult_mul_pow le_rfl).subtype fun r : ℝ ↦ |r| ≤ c
  have hdom : Summable
      (fun r : {r : ℝ // |r| ≤ c} ↦ ((K.specMult r.val : ℝ) * r.val ^ 2) * c ^ (k - 2)) :=
    hsum_sq.mul_right _
  have hle : ∀ r : {r : ℝ // |r| ≤ c},
      ‖(K.specMult r.val : ℝ) * r.val ^ k‖ ≤ ((K.specMult r.val : ℝ) * r.val ^ 2) * c ^ (k - 2) :=
    fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
        show |r.val| ^ k = r.val ^ 2 * |r.val| ^ (k - 2) by
          rw [← sq_abs r.val, ← pow_add, Nat.add_sub_cancel' hk], mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) r.property (k - 2)) (sq_nonneg _))
        (Nat.cast_nonneg _)
  have hsum_norm : Summable (fun r : {r : ℝ // |r| ≤ c} ↦ ‖(K.specMult r.val : ℝ) * r.val ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
  have hsub_le : (∑' r : {r : ℝ // |r| ≤ c}, (K.specMult r.val : ℝ) * r.val ^ 2) ≤ l2sq μ K := by
    change (∑' r : ↑({r : ℝ | |r| ≤ c} : Set ℝ), (K.specMult r.val : ℝ) * r.val ^ 2) ≤ l2sq μ K
    rw [tsum_subtype {r : ℝ | |r| ≤ c} (fun r : ℝ ↦ (K.specMult r : ℝ) * r ^ 2),
      K.l2sq_eq_tsum_specMult]
    exact ((K.summable_specMult_mul_pow le_rfl).indicator _).tsum_le_tsum
      (fun r ↦ Set.indicator_le_self' (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) r)
      (K.summable_specMult_mul_pow le_rfl)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans <|
    (hsum_norm.tsum_le_tsum hle hdom).trans <|
      tsum_mul_right.trans_le (mul_le_mul_of_nonneg_right hsub_le (pow_nonneg hc (k - 2)))

private theorem not_infinite_of_abs_mul_pow_le {ν α₀ M c : ℝ} (hν : 0 < ν) (hα₀ : 0 ≤ α₀)
    (hαν : α₀ < ν) (hc : c ≠ 0) {S : Set ℕ}
    (hS_le : ∀ k ∈ S, 2 ≤ k → |c * ν ^ k| ≤ M * α₀ ^ (k - 2)) : ¬ S.Infinite := by
  intro hS
  have htend : Filter.Tendsto (fun m : ℕ ↦ M * (α₀ / ν) ^ m) Filter.atTop (nhds (M * 0)) :=
    Filter.Tendsto.const_mul M
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hα₀ hν.le) ((div_lt_one hν).2 hαν))
  have hpos : M * 0 < |c| * ν ^ 2 := by
    rw [mul_zero]; exact mul_pos (abs_pos.2 hc) (sq_pos_of_pos hν)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htend.eventually (gt_mem_nhds hpos))
  obtain ⟨k, hkS, hkgt⟩ := hS.exists_gt (N + 2)
  have hk2 : 2 ≤ k := by omega
  have hbound := hS_le k hkS hk2
  rw [abs_mul, abs_pow, abs_of_pos hν,
    show ν ^ k = ν ^ 2 * ν ^ (k - 2) by rw [← pow_add, Nat.add_sub_cancel' hk2],
    ← mul_assoc] at hbound
  have hdiv : |c| * ν ^ 2 ≤ M * (α₀ / ν) ^ (k - 2) := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hν (k - 2))]
    exact hbound
  exact (hN (k - 2) (by omega)).not_ge hdiv

private theorem specMult_eq_of_infinite_odd_even_tsum_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (K₁ : SymmKernel Ω₁ μ₁) (K₂ : SymmKernel Ω₂ μ₂)
    (hodd : {k : ℕ | Odd k ∧ (∑' r : ℝ, (K₁.specMult r : ℝ) * r ^ k) =
        ∑' r : ℝ, (K₂.specMult r : ℝ) * r ^ k}.Infinite)
    (heven : {k : ℕ | Even k ∧ (∑' r : ℝ, (K₁.specMult r : ℝ) * r ^ k) =
        ∑' r : ℝ, (K₂.specMult r : ℝ) * r ^ k}.Infinite) :
    K₁.specMult = K₂.specMult := by
  classical
  by_contra hne
  obtain ⟨lam₀, hlam₀⟩ := Function.ne_iff.1 hne
  have hlam₀_ne : lam₀ ≠ 0 := by rintro rfl; exact hlam₀ (by simp)
  have hc₀_pos : 0 < |lam₀| / 2 := half_pos (abs_pos.2 hlam₀_ne)
  have hDtop_fin : Set.Finite {r : ℝ | |lam₀| / 2 < |r| ∧ K₁.specMult r ≠ K₂.specMult r} :=
    ((K₁.finite_specMult_ne_zero_of_abs_gt hc₀_pos).union
      (K₂.finite_specMult_ne_zero_of_abs_gt hc₀_pos)).subset fun r ⟨hr1, hr2⟩ ↦ by
        by_cases h1 : K₁.specMult r = 0
        · exact Or.inr ⟨hr1, fun h2 ↦ hr2 (h1.trans h2.symm)⟩
        · exact Or.inl ⟨hr1, h1⟩
  let Ftop : Finset ℝ := hDtop_fin.toFinset
  have hlam₀_mem : lam₀ ∈ Ftop :=
    hDtop_fin.mem_toFinset.2 ⟨half_lt_self (abs_pos.2 hlam₀_ne), hlam₀⟩
  have hFtop_ne : (Ftop.image abs).Nonempty := ⟨|lam₀|, Finset.mem_image_of_mem abs hlam₀_mem⟩
  let ν : ℝ := (Ftop.image abs).max' hFtop_ne
  have hlam₀_le_ν : |lam₀| ≤ ν := Finset.le_max' _ _ (Finset.mem_image_of_mem abs hlam₀_mem)
  have hν_pos : 0 < ν := (abs_pos.2 hlam₀_ne).trans_le hlam₀_le_ν
  have hc₀_lt_ν : |lam₀| / 2 < ν := (half_lt_self (abs_pos.2 hlam₀_ne)).trans_le hlam₀_le_ν
  obtain ⟨r_max, hr_max_mem, hr_max_abs⟩ := Finset.mem_image.1 (Finset.max'_mem _ hFtop_ne)
  have hr_max_diff : K₁.specMult r_max ≠ K₂.specMult r_max :=
    (hDtop_fin.mem_toFinset.1 hr_max_mem).2
  have hgt_ν_eq : ∀ r : ℝ, ν < |r| → K₁.specMult r = K₂.specMult r := fun r hr ↦ by
    by_contra hrdiff
    exact hr.not_ge (Finset.le_max' _ _
      (Finset.mem_image_of_mem abs (hDtop_fin.mem_toFinset.2 ⟨hc₀_lt_ν.trans hr, hrdiff⟩)))
  let Smid : Finset ℝ :=
    ((K₁.finite_specMult_ne_zero_of_abs_gt (half_pos hν_pos)).toFinset ∪
      (K₂.finite_specMult_ne_zero_of_abs_gt (half_pos hν_pos)).toFinset).filter (fun r ↦ |r| < ν)
  let A : Finset ℝ := insert (ν / 2) (Smid.image abs)
  let α₀ : ℝ := A.max' (Finset.insert_nonempty _ _)
  have hhalf_le_α₀ : ν / 2 ≤ α₀ := Finset.le_max' A (ν / 2) (Finset.mem_insert_self _ _)
  have hα₀_pos : 0 < α₀ := (half_pos hν_pos).trans_le hhalf_le_α₀
  have hα₀_lt_ν : α₀ < ν := (Finset.max'_lt_iff A _).2 fun x hx ↦ by
    rcases Finset.mem_insert.1 hx with rfl | hx_img
    · exact half_lt_self hν_pos
    · obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.1 hx_img
      exact (Finset.mem_filter.1 hr_mem).2
  have hgap_zero : ∀ r : ℝ, α₀ < |r| → |r| < ν → K₁.specMult r = 0 ∧ K₂.specMult r = 0 := by
    intro r hrα hrν
    have hr_half : ν / 2 < |r| := hhalf_le_α₀.trans_lt hrα
    refine ⟨?_, ?_⟩
    · by_contra h1
      have hmem : r ∈ Smid := Finset.mem_filter.2 ⟨Finset.mem_union_left _
        ((K₁.finite_specMult_ne_zero_of_abs_gt (half_pos hν_pos)).mem_toFinset.2 ⟨hr_half, h1⟩),
        hrν⟩
      exact hrα.not_ge (Finset.le_max' A |r| (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem abs hmem)))
    · by_contra h2
      have hmem : r ∈ Smid := Finset.mem_filter.2 ⟨Finset.mem_union_right _
        ((K₂.finite_specMult_ne_zero_of_abs_gt (half_pos hν_pos)).mem_toFinset.2 ⟨hr_half, h2⟩),
        hrν⟩
      exact hrα.not_ge (Finset.le_max' A |r| (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem abs hmem)))
  let δ : ℝ → ℝ := fun r ↦ (K₁.specMult r : ℝ) - (K₂.specMult r : ℝ)
  have hhead_bound : ∀ k : ℕ, 2 ≤ k →
      (∑' r : ℝ, (K₁.specMult r : ℝ) * r ^ k) = (∑' r : ℝ, (K₂.specMult r : ℝ) * r ^ k) →
      |δ ν * ν ^ k + δ (-ν) * (-ν) ^ k| ≤ (l2sq μ₁ K₁ + l2sq μ₂ K₂) * α₀ ^ (k - 2) := by
    intro k hk htsum
    let F₁ := (K₁.finite_specMult_ne_zero_of_abs_gt hα₀_pos).toFinset
    let F₂ := (K₂.finite_specMult_ne_zero_of_abs_gt hα₀_pos).toFinset
    let F : Finset ℝ := F₁ ∪ F₂ ∪ {ν, -ν}
    have hF_gt : ∀ r ∈ F, α₀ < |r| := fun r hr ↦ by
      rcases Finset.mem_union.1 hr with h12 | hpair
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · exact ((K₁.finite_specMult_ne_zero_of_abs_gt hα₀_pos).mem_toFinset.1 h1).1
        · exact ((K₂.finite_specMult_ne_zero_of_abs_gt hα₀_pos).mem_toFinset.1 h2).1
      · rcases Finset.mem_insert.1 hpair with rfl | hneg
        · rwa [abs_of_pos hν_pos]
        · rw [Finset.mem_singleton.1 hneg, abs_neg, abs_of_pos hν_pos]; exact hα₀_lt_ν
    have hsum1 : ∑ r ∈ F₁, (K₁.specMult r : ℝ) * r ^ k = ∑ r ∈ F, (K₁.specMult r : ℝ) * r ^ k :=
      Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
        fun r hrF hrF₁ ↦ by
          have hz : K₁.specMult r = 0 := by
            by_contra h1
            exact hrF₁ ((K₁.finite_specMult_ne_zero_of_abs_gt hα₀_pos).mem_toFinset.2
              ⟨hF_gt r hrF, h1⟩)
          simp [hz]
    have hsum2 : ∑ r ∈ F₂, (K₂.specMult r : ℝ) * r ^ k = ∑ r ∈ F, (K₂.specMult r : ℝ) * r ^ k :=
      Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left)
        fun r hrF hrF₂ ↦ by
          have hz : K₂.specMult r = 0 := by
            by_contra h2
            exact hrF₂ ((K₂.finite_specMult_ne_zero_of_abs_gt hα₀_pos).mem_toFinset.2
              ⟨hF_gt r hrF, h2⟩)
          simp [hz]
    have hdiff_F : ∑ r ∈ F, δ r * r ^ k = δ ν * ν ^ k + δ (-ν) * (-ν) ^ k := by
      rw [← Finset.sum_subset (Finset.subset_union_right : ({ν, -ν} : Finset ℝ) ⊆ F)]
      · exact Finset.sum_pair (by linarith)
      · intro r hrF hr_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
        rcases lt_trichotomy |r| ν with hlt | heq | hgt
        · obtain ⟨hz1, hz2⟩ := hgap_zero r (hF_gt r hrF) hlt; simp [δ, hz1, hz2]
        · rcases abs_eq hν_pos.le |>.1 heq with rfl | rfl
          · exact False.elim (hr_not.1 rfl)
          · exact False.elim (hr_not.2 rfl)
        · simp [δ, hgt_ν_eq r hgt]
    rw [K₁.tsum_specMult_mul_pow_eq_sum_add_tsum_abs_le hα₀_pos hk,
      K₂.tsum_specMult_mul_pow_eq_sum_add_tsum_abs_le hα₀_pos hk, hsum1, hsum2] at htsum
    have hsub_head : δ ν * ν ^ k + δ (-ν) * (-ν) ^ k =
        (∑' r : {r : ℝ // |r| ≤ α₀}, (K₂.specMult r.val : ℝ) * r.val ^ k) -
          ∑' r : {r : ℝ // |r| ≤ α₀}, (K₁.specMult r.val : ℝ) * r.val ^ k := by
      rw [← hdiff_F]
      have hlin : ∑ r ∈ F, δ r * r ^ k =
          (∑ r ∈ F, (K₁.specMult r : ℝ) * r ^ k) - ∑ r ∈ F, (K₂.specMult r : ℝ) * r ^ k := by
        simp_rw [δ, sub_mul, Finset.sum_sub_distrib]
      linarith
    rw [hsub_head]
    exact (abs_sub _ _).trans <|
      (add_le_add (abs_tsum_specMult_tail_le K₂ hα₀_pos.le hk)
        (abs_tsum_specMult_tail_le K₁ hα₀_pos.le hk)).trans_eq (by ring)
  have hδ_ne : δ ν + δ (-ν) ≠ 0 ∨ δ ν - δ (-ν) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases abs_eq hν_pos.le |>.1 hr_max_abs with hrm | hrm
    · have h0 : δ r_max = 0 := by rw [hrm]; linarith [hboth.1, hboth.2]
      exact hr_max_diff (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h0))
    · have h0 : δ r_max = 0 := by rw [hrm]; linarith [hboth.1, hboth.2]
      exact hr_max_diff (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h0))
  rcases hδ_ne with hev_ne | hodd_ne
  · exact not_infinite_of_abs_mul_pow_le (M := l2sq μ₁ K₁ + l2sq μ₂ K₂) hν_pos hα₀_pos.le hα₀_lt_ν
      hev_ne (fun k hkS hk2 ↦ by
        have h := hhead_bound k hk2 hkS.2
        rwa [hkS.1.neg_pow, ← add_mul] at h) heven
  · exact not_infinite_of_abs_mul_pow_le (M := l2sq μ₁ K₁ + l2sq μ₂ K₂) hν_pos hα₀_pos.le hα₀_lt_ν
      hodd_ne (fun k hkS hk2 ↦ by
        have h := hhead_bound k hk2 hkS.2
        rwa [hkS.1.neg_pow, mul_neg, ← sub_eq_add_neg, ← sub_mul] at h) hodd

/-- **Asymptotic cycle determination of graphon spectra**: if $t(C_k, U) = t(C_k, W)$ holds for
infinitely many odd $k$ and infinitely many even $k$, then $U$ and $W$ have identical nonzero
spectral multiplicity functions. -/
theorem specMult_eq_of_infinite_odd_even_cycle {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    (hodd : {k : ℕ | Odd k ∧
      homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W}.Infinite)
    (heven : {k : ℕ | Even k ∧
      homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W}.Infinite) :
    U.toSymmKernel.specMult = W.toSymmKernel.specMult := by
  have hfin3 : (Set.Iio 3 : Set ℕ).Finite := Set.finite_Iio 3
  have hodd' : {k : ℕ | Odd k ∧ (∑' r : ℝ, (U.toSymmKernel.specMult r : ℝ) * r ^ k) =
      ∑' r : ℝ, (W.toSymmKernel.specMult r : ℝ) * r ^ k}.Infinite := by
    refine (hodd.sdiff hfin3).mono fun k hk ↦ ?_
    obtain ⟨⟨hk_odd, hk_eq⟩, hk_ge⟩ := hk
    have hk3 : 3 ≤ k := not_lt.1 hk_ge
    exact ⟨hk_odd, by simpa only [homDensity_cycleGraph_eq_tsum_specMult U hk3,
      homDensity_cycleGraph_eq_tsum_specMult W hk3] using hk_eq⟩
  have heven' : {k : ℕ | Even k ∧ (∑' r : ℝ, (U.toSymmKernel.specMult r : ℝ) * r ^ k) =
      ∑' r : ℝ, (W.toSymmKernel.specMult r : ℝ) * r ^ k}.Infinite := by
    refine (heven.sdiff hfin3).mono fun k hk ↦ ?_
    obtain ⟨⟨hk_even, hk_eq⟩, hk_ge⟩ := hk
    have hk3 : 3 ≤ k := not_lt.1 hk_ge
    exact ⟨hk_even, by simpa only [homDensity_cycleGraph_eq_tsum_specMult U hk3,
      homDensity_cycleGraph_eq_tsum_specMult W hk3] using hk_eq⟩
  exact specMult_eq_of_infinite_odd_even_tsum_eq U.toSymmKernel W.toSymmKernel hodd' heven'

end SpectralDetermination

/-! ### 3. Orthogonal-complement unitary equivalence, 5-way TFAE, and full-space conjugacy -/

section UnitaryEquivalences

private theorem exists_hilbertBasis_ker_orth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (K : SymmKernel Ω μ) {m : ℝ → ℕ} (hm : K.specMult = m) :
    ∃ b : HilbertBasis (Σ r : {r : ℝ // m r ≠ 0}, Fin (m r.val)) ℝ
        (LinearMap.ker (K.integralCLM : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ))ᗮ,
      ∀ p : (Σ r : {r : ℝ // m r ≠ 0}, Fin (m r.val)),
        K.integralCLM (b p : Lp ℝ 2 μ) = p.fst.val • (b p : Lp ℝ 2 μ) := by
  set N := (LinearMap.ker (K.integralCLM : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ))ᗮ
  let E : ℝ → Submodule ℝ (Lp ℝ 2 μ) :=
    fun r ↦ Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 μ)) r
  have hmr : ∀ r : ℝ, K.specMult r = m r := congrFun hm
  have hr_ne_zero : ∀ r : {r : ℝ // m r ≠ 0}, r.val ≠ 0 := fun r hr0 ↦
    r.property (by rw [← hmr r.val, hr0, K.specMult_zero])
  have hFD : ∀ r : {r : ℝ // m r ≠ 0}, FiniteDimensional ℝ (E r.val) := fun r ↦
    K.finiteDimensional_eigenspace (hr_ne_zero r)
  have hfinrank : ∀ r : {r : ℝ // m r ≠ 0}, Module.finrank ℝ (E r.val) = m r.val := fun r ↦ by
    rw [← hmr r.val, ← K.specMult_of_ne_zero (hr_ne_zero r)]
  have hob : ∀ r : {r : ℝ // m r ≠ 0},
      ∃ b : OrthonormalBasis (Fin (m r.val)) ℝ (E r.val), True := fun r ↦ by
    have _ : FiniteDimensional ℝ (E r.val) := hFD r
    exact ⟨(stdOrthonormalBasis ℝ (E r.val)).reindex (finCongr (hfinrank r)), trivial⟩
  choose ob _ using hob
  have hmem_N : ∀ (r : {r : ℝ // m r ≠ 0}) (x : E r.val), (x : Lp ℝ 2 μ) ∈ N := fun r x ↦ by
    have hx : K.integralCLM x.val = r.val • x.val := Module.End.mem_eigenspace_iff.1 x.property
    rw [show x.val = r.val⁻¹ • K.integralCLM x.val by rw [hx, inv_smul_smul₀ (hr_ne_zero r)]]
    exact N.smul_mem _ (K.integralCLM_mem_ker_orthogonal x.val)
  let v : (Σ r : {r : ℝ // m r ≠ 0}, Fin (m r.val)) → N :=
    fun p ↦ ⟨(ob p.fst p.snd : Lp ℝ 2 μ), hmem_N p.fst (ob p.fst p.snd)⟩
  have hortho_fam : OrthogonalFamily ℝ (fun r : {r : ℝ // m r ≠ 0} ↦ E r.val)
      (fun r ↦ (E r.val).subtypeₗᵢ) :=
    fun r₁ r₂ hr12 ↦ K.isSelfAdjoint_integralCLM.isSymmetric.orthogonalFamily_eigenspaces
      (Subtype.coe_ne_coe.2 hr12)
  have hv_ortho : Orthonormal ℝ v :=
    (N.subtypeₗᵢ.orthonormal_comp_iff).1
      (hortho_fam.orthonormal_sigma_orthonormal fun r ↦ (ob r).orthonormal)
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    refine Subtype.ext ?_
    have hy_all : y.val ∈ (⨆ mu : ℝ, E mu)ᗮ := by
      rw [← Submodule.iInf_orthogonal]; simp only [Submodule.mem_iInf]
      intro mu; rw [Submodule.mem_orthogonal']; intro z hz
      rcases eq_or_ne mu 0 with rfl | hmu0
      · have hz_ker : z ∈ LinearMap.ker (K.integralCLM : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) := by
          simpa [E, Module.End.eigenspace_zero] using hz
        exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal _ _).1 y.property z hz_ker)
      · by_cases hmu_m : m mu = 0
        · have hbot : E mu = ⊥ :=
            (K.specMult_eq_zero_iff mu).1 ((hmr mu).trans hmu_m) |>.resolve_left hmu0
          rw [hbot, Submodule.mem_bot] at hz; rw [hz, inner_zero_right]
        · let r : {r : ℝ // m r ≠ 0} := ⟨mu, hmu_m⟩
          have hz_sum : (⟨z, hz⟩ : E r.val) =
              ∑ j : Fin (m r.val), ((ob r).repr ⟨z, hz⟩ j) • ob r j :=
            ((ob r).sum_repr ⟨z, hz⟩).symm
          have hz_val : z =
              ∑ j : Fin (m r.val), ((ob r).repr ⟨z, hz⟩ j) • (ob r j : Lp ℝ 2 μ) := by
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hz_sum
          rw [hz_val, inner_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj0 : ⟪y.val, (ob r j : Lp ℝ 2 μ)⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal' _ y).1 hy (v ⟨r, j⟩) (Submodule.subset_span ⟨⟨r, j⟩, rfl⟩)
          rw [real_inner_smul_right, hj0, mul_zero]
    have hiSup_bot : (⨆ mu : ℝ, E mu)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
        K.isCompactOperator_integralCLM K.isSelfAdjoint_integralCLM.isSymmetric
    rwa [hiSup_bot, Submodule.mem_bot] at hy_all
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot, fun p ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact Module.End.mem_eigenspace_iff.1 (ob p.fst p.snd).property

private def kerOrthCLM {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (K : SymmKernel Ω μ) :
    (LinearMap.ker (K.integralCLM : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ))ᗮ →L[ℝ]
      (LinearMap.ker (K.integralCLM : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ))ᗮ where
  toLinearMap :=
    { toFun := fun v ↦ ⟨K.integralCLM v.val, K.integralCLM_mem_ker_orthogonal v.val⟩
      map_add' := fun u v ↦ Subtype.ext (map_add K.integralCLM u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext (map_smul K.integralCLM c v.val) }
  cont := (K.integralCLM.continuous.comp continuous_subtypeVal).subtype_mk _

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}

/-- **Orthogonal-complement unitary intertwining from equal spectral multiplicities**: if two
graphons $U$ and $W$ satisfy `U.toSymmKernel.specMult = W.toSymmKernel.specMult`, then there exists
a linear isometric equivalence $(\ker T_W)^\perp \simeq_{\mathrm{li}} (\ker T_U)^\perp$
intertwining the restricted integral operators. -/
theorem exists_ker_orth_linearIsometryEquiv_of_specMult_eq
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (hspec : U.toSymmKernel.specMult = W.toSymmKernel.specMult) :
    ∃ T : (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂))ᗮ ≃ₗᵢ[ℝ]
        (LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁))ᗮ,
      ∀ v : (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂))ᗮ,
        (T ⟨W.toSymmKernel.integralCLM v.val,
            W.toSymmKernel.integralCLM_mem_ker_orthogonal v.val⟩ : Lp ℝ 2 μ₁) =
          U.toSymmKernel.integralCLM (T v : Lp ℝ 2 μ₁) := by
  classical
  let NW := (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂))ᗮ
  let NU := (LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁))ᗮ
  obtain ⟨bW, hbW⟩ := exists_hilbertBasis_ker_orth W.toSymmKernel rfl
  obtain ⟨bU, hbU⟩ := exists_hilbertBasis_ker_orth U.toSymmKernel hspec
  let T : NW ≃ₗᵢ[ℝ] NU := bW.repr.trans bU.repr.symm
  let RW : NW →L[ℝ] NW := kerOrthCLM W.toSymmKernel
  let RU : NU →L[ℝ] NU := kerOrthCLM U.toSymmKernel
  have hTb : ∀ p, T (bW p) = bU p := fun p ↦ by simp [T, HilbertBasis.repr_self]
  have hconj_clm : (T : NW →L[ℝ] NU) ∘L RW = RU ∘L (T : NW →L[ℝ] NU) := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 bW.dense_span) ?_
    rintro _ ⟨p, rfl⟩
    have hRWp : RW (bW p) = p.fst.val • bW p := Subtype.ext (hbW p)
    have hRUp : RU (bU p) = p.fst.val • bU p := Subtype.ext (hbU p)
    change T (RW (bW p)) = RU (T (bW p))
    rw [hRWp, map_smul, hTb p, hRUp]
  exact ⟨T, fun v ↦ congrArg Subtype.val (DFunLike.congr_fun hconj_clm v)⟩

/-- **Spectral multiplicity equality from orthogonal-complement unitary intertwining**: if a linear
isometric equivalence $(\ker T_W)^\perp \simeq_{\mathrm{li}} (\ker T_U)^\perp$ intertwines the
restrictions of $T_W$ and $T_U$, then `U.toSymmKernel.specMult = W.toSymmKernel.specMult`. -/
theorem specMult_eq_of_ker_orth_linearIsometryEquiv_conj
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (T : (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂))ᗮ ≃ₗᵢ[ℝ]
      (LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁))ᗮ)
    (hconj : ∀ v : (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂))ᗮ,
      (T ⟨W.toSymmKernel.integralCLM v.val,
          W.toSymmKernel.integralCLM_mem_ker_orthogonal v.val⟩ : Lp ℝ 2 μ₁) =
        U.toSymmKernel.integralCLM (T v : Lp ℝ 2 μ₁)) :
    U.toSymmKernel.specMult = W.toSymmKernel.specMult := by
  let NW := (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂))ᗮ
  let NU := (LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁))ᗮ
  let RW : NW →L[ℝ] NW := kerOrthCLM W.toSymmKernel
  let RU : NU →L[ℝ] NU := kerOrthCLM U.toSymmKernel
  funext lam
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · rw [U.toSymmKernel.specMult_of_ne_zero hlam, W.toSymmKernel.specMult_of_ne_zero hlam]
    have hU_sub := ContinuousLinearMap.finrank_eigenspace_eq_of_isometry_conj NU.subtypeₗᵢ
      (M := RU) (Q := U.toSymmKernel.integralCLM) (fun _ ↦ rfl)
      (by rintro _ ⟨u, rfl⟩; exact ⟨⟨_, U.toSymmKernel.integralCLM_mem_ker_orthogonal u⟩, rfl⟩)
      hlam
    have hW_sub := ContinuousLinearMap.finrank_eigenspace_eq_of_isometry_conj NW.subtypeₗᵢ
      (M := RW) (Q := W.toSymmKernel.integralCLM) (fun _ ↦ rfl)
      (by rintro _ ⟨w, rfl⟩; exact ⟨⟨_, W.toSymmKernel.integralCLM_mem_ker_orthogonal w⟩, rfl⟩)
      hlam
    have hTWU := ContinuousLinearMap.finrank_eigenspace_eq_of_isometry_conj T.toLinearIsometry
      (M := RW) (Q := RU) (fun v ↦ Subtype.ext (hconj v).symm)
      (fun y _ ↦ ⟨T.symm y, T.apply_symm_apply y⟩) hlam
    rw [← hU_sub, ← hW_sub, hTWU]

/-- **Unconditional five-way spectral characterization of graphon cospectrality**:
for any graphons $U$ and $W$ on arbitrary probability spaces $(\Omega_1, \mu_1)$ and
$(\Omega_2, \mu_2)$, the following are equivalent:
1. $t(C_k, U) = t(C_k, W)$ for every $k > 3$,
2. `AreCospectral U W` ($t(C_k, U) = t(C_k, W)$ for every $k \ge 3$),
3. $t(C_k, U) = t(C_k, W)$ for infinitely many odd $k$ and infinitely many even $k$,
4. `U.toSymmKernel.specMult = W.toSymmKernel.specMult`,
5. there exists a linear isometric equivalence
   $(\ker T_W)^\perp \simeq_{\mathrm{li}} (\ker T_U)^\perp$ intertwining $T_W$ and $T_U$. -/
theorem cospectral_tfae [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    List.TFAE
      [∀ k : ℕ, 3 < k →
          homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W,
        AreCospectral U W,
        {k : ℕ | Odd k ∧
            homDensity (SimpleGraph.cycleGraph k) U =
              homDensity (SimpleGraph.cycleGraph k) W}.Infinite ∧
          {k : ℕ | Even k ∧
              homDensity (SimpleGraph.cycleGraph k) U =
                homDensity (SimpleGraph.cycleGraph k) W}.Infinite,
        U.toSymmKernel.specMult = W.toSymmKernel.specMult,
        ∃ T : (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂))ᗮ ≃ₗᵢ[ℝ]
            (LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁))ᗮ,
          ∀ v, (T ⟨W.toSymmKernel.integralCLM v.val,
              W.toSymmKernel.integralCLM_mem_ker_orthogonal v.val⟩ : Lp ℝ 2 μ₁) =
            U.toSymmKernel.integralCLM (T v : Lp ℝ 2 μ₁)] := by
  tfae_have 2 → 1 := fun h k hk ↦ h.homDensity_cycleGraph_eq hk.le
  tfae_have 1 → 3 := fun h ↦
    ⟨Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 5)
        (fun a b hab ↦ by dsimp only at hab; omega)
        (fun m ↦ ⟨⟨m + 2, by ring⟩, h (2 * m + 5) (by omega)⟩),
      Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 4)
        (fun a b hab ↦ by dsimp only at hab; omega)
        (fun m ↦ ⟨⟨m + 2, by ring⟩, h (2 * m + 4) (by omega)⟩)⟩
  tfae_have 3 → 4 := fun ⟨hodd, heven⟩ ↦ specMult_eq_of_infinite_odd_even_cycle U W hodd heven
  tfae_have 4 → 5 := exists_ker_orth_linearIsometryEquiv_of_specMult_eq
  tfae_have 5 → 4 := fun ⟨T, hT⟩ ↦ specMult_eq_of_ker_orth_linearIsometryEquiv_conj T hT
  tfae_have 4 → 2 := fun hspec ↦ (areCospectral_def U W).2 fun k hk ↦ by
    rw [homDensity_cycleGraph_eq_tsum_specMult U hk, homDensity_cycleGraph_eq_tsum_specMult W hk,
      hspec]
  tfae_finish

/-- Graphons are cospectral if and only if their nonzero spectral multiplicity functions agree. -/
theorem areCospectral_iff_specMult_eq [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    AreCospectral U W ↔ U.toSymmKernel.specMult = W.toSymmKernel.specMult :=
  (cospectral_tfae U W).out 2 4

/-- Equality of cycle densities for $k > 3$ already implies `AreCospectral` (including $k = 3$). -/
theorem areCospectral_iff_forall_gt_three [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    AreCospectral U W ↔
      ∀ k : ℕ, 3 < k →
        homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W :=
  (cospectral_tfae U W).out 2 1

/-- Cospectral graphons have identical nonzero spectral multiplicity functions. -/
theorem AreCospectral.specMult_eq [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : AreCospectral U W) :
    U.toSymmKernel.specMult = W.toSymmKernel.specMult :=
  (areCospectral_iff_specMult_eq U W).1 h

/-- Cospectral graphons have equal squared $L^2$ norms `l2sq`. -/
theorem AreCospectral.l2sq_eq [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : AreCospectral U W) :
    l2sq μ₁ U.toSymmKernel = l2sq μ₂ W.toSymmKernel := by
  rw [Graphon.l2sq_eq_tsum_specMult, Graphon.l2sq_eq_tsum_specMult, h.specMult_eq]

private theorem proj_add_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [S.HasOrthogonalProjection] (u : S) (v : Sᗮ) :
    S.orthogonalProjectionOnto (u.val + v.val) = u ∧
      Sᗮ.orthogonalProjectionOnto (u.val + v.val) = v :=
  ⟨by rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.2 v.property, add_zero],
    by rw [map_add,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (S.le_orthogonal_orthogonal u.property),
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v, zero_add]⟩

private def glueOrthogonalLinearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (S₁ : Submodule ℝ H₁) (S₂ : Submodule ℝ H₂)
    [S₁.HasOrthogonalProjection] [S₂.HasOrthogonalProjection]
    (e₁ : S₂ ≃ₗᵢ[ℝ] S₁) (e₂ : S₂ᗮ ≃ₗᵢ[ℝ] S₁ᗮ) : H₂ ≃ₗᵢ[ℝ] H₁ :=
  have hdecomp₁ : ∀ y : H₁, (S₁.orthogonalProjectionOnto y : H₁) +
      (S₁ᗮ.orthogonalProjectionOnto y : H₁) = y := fun y ↦ by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val, add_sub_cancel]
  have hdecomp₂ : ∀ x : H₂, (S₂.orthogonalProjectionOnto x : H₂) +
      (S₂ᗮ.orthogonalProjectionOnto x : H₂) = x := fun x ↦ by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val, add_sub_cancel]
  { toFun := fun x ↦ (e₁ (S₂.orthogonalProjectionOnto x) : H₁) +
      (e₂ (S₂ᗮ.orthogonalProjectionOnto x) : H₁)
    map_add' := fun x y ↦ by simp only [map_add, Submodule.coe_add]; abel
    map_smul' := fun c x ↦ by simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add]
    invFun := fun y ↦ (e₁.symm (S₁.orthogonalProjectionOnto y) : H₂) +
      (e₂.symm (S₁ᗮ.orthogonalProjectionOnto y) : H₂)
    left_inv := fun x ↦ by
      dsimp only
      obtain ⟨hp1, hp2⟩ := proj_add_eq S₁ (e₁ (S₂.orthogonalProjectionOnto x))
        (e₂ (S₂ᗮ.orthogonalProjectionOnto x))
      rw [hp1, hp2, e₁.symm_apply_apply, e₂.symm_apply_apply, hdecomp₂ x]
    right_inv := fun y ↦ by
      dsimp only
      obtain ⟨hp1, hp2⟩ := proj_add_eq S₂ (e₁.symm (S₁.orthogonalProjectionOnto y))
        (e₂.symm (S₁ᗮ.orthogonalProjectionOnto y))
      rw [hp1, hp2, e₁.apply_symm_apply, e₂.apply_symm_apply, hdecomp₁ y]
    norm_map' := fun x ↦ by
      let p := S₂.orthogonalProjectionOnto x
      let q := S₂ᗮ.orthogonalProjectionOnto x
      have horth₁ : ⟪(e₁ p : H₁), (e₂ q : H₁)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).1 (e₂ q).property (e₁ p).val (e₁ p).property
      have horth₂ : ⟪(p : H₂), (q : H₂)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).1 q.property p.val p.property
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      calc ‖(e₁ p : H₁) + (e₂ q : H₁)‖ ^ 2
          = ‖(e₁ p : H₁)‖ ^ 2 + ‖(e₂ q : H₁)‖ ^ 2 := by
            simpa [sq] using
              norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (e₁ p : H₁) (e₂ q : H₁) horth₁
        _ = ‖(p : H₂)‖ ^ 2 + ‖(q : H₂)‖ ^ 2 := by
            rw [Submodule.norm_coe, Submodule.norm_coe, e₁.norm_map, e₂.norm_map,
              Submodule.norm_coe, Submodule.norm_coe]
        _ = ‖(p : H₂) + (q : H₂)‖ ^ 2 := by
            symm
            simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p : H₂) (q : H₂)
              horth₂
        _ = ‖x‖ ^ 2 := by rw [hdecomp₂ x] }

/-- **Full-space unitary conjugacy implies spectral equality, cospectrality, and kernel isometry**:
if a linear isometric equivalence $T \colon L^2(\mu_2) \simeq_{\mathrm{li}} L^2(\mu_1)$ intertwines
$T_W$ and $T_U$, then $U$ and $W$ have equal `specMult`, are cospectral, and have linearly isometric
kernels $\ker T_W \simeq_{\mathrm{li}} \ker T_U$. -/
theorem areCospectral_of_unitary_conj [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : ∃ T : Lp ℝ 2 μ₂ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₁,
      (T : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₁) ∘L W.toSymmKernel.integralCLM =
        U.toSymmKernel.integralCLM ∘L (T : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₁)) :
    U.toSymmKernel.specMult = W.toSymmKernel.specMult ∧
      AreCospectral U W ∧
      Nonempty (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂) ≃ₗᵢ[ℝ]
        LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁)) := by
  obtain ⟨T, hconj⟩ := h
  have hspec :=
    SymmKernel.specMult_eq_of_linearIsometryEquiv_conj U.toSymmKernel W.toSymmKernel T hconj
  let KW := LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂)
  let KU := LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁)
  have hmem_U : ∀ x : KW, T x.val ∈ KU := fun x ↦ LinearMap.mem_ker.2 <| by
    simpa [LinearMap.mem_ker.1 x.property] using (DFunLike.congr_fun hconj x.val).symm
  have hmem_W : ∀ y : KU, T.symm y.val ∈ KW := fun y ↦ LinearMap.mem_ker.2 <| T.injective <| by
    simpa [T.apply_symm_apply, LinearMap.mem_ker.1 y.property] using
      DFunLike.congr_fun hconj (T.symm y.val)
  exact ⟨hspec, (areCospectral_iff_specMult_eq U W).2 hspec,
    ⟨{ toFun := fun x ↦ ⟨T x.val, hmem_U x⟩
       map_add' := fun x₁ x₂ ↦ Subtype.ext (T.map_add x₁.val x₂.val)
       map_smul' := fun c x ↦ Subtype.ext (T.map_smul c x.val)
       invFun := fun y ↦ ⟨T.symm y.val, hmem_W y⟩
       left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply x.val)
       right_inv := fun y ↦ Subtype.ext (T.apply_symm_apply y.val)
       norm_map' := fun x ↦ T.norm_map x.val }⟩⟩

/-- **Full-space unitary characterization of cospectrality under kernel isometry**: when
$\ker T_W$ and $\ker T_U$ are linearly isometric, `AreCospectral U W` is equivalent to the existence
of a full-space linear isometric equivalence $T \colon L^2(\mu_2) \simeq_{\mathrm{li}} L^2(\mu_1)$
intertwining $T_W$ and $T_U$. -/
theorem cospectral_iff_unitary_conj_of_ker_iso [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (hker : Nonempty (LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂) ≃ₗᵢ[ℝ]
      LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁))) :
    AreCospectral U W ↔
      ∃ T : Lp ℝ 2 μ₂ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₁,
        (T : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₁) ∘L W.toSymmKernel.integralCLM =
          U.toSymmKernel.integralCLM ∘L (T : Lp ℝ 2 μ₂ →L[ℝ] Lp ℝ 2 μ₁) := by
  refine ⟨fun hcos ↦ ?_, fun h ↦ (areCospectral_of_unitary_conj h).2.1⟩
  obtain ⟨Tker⟩ := hker
  obtain ⟨Torth, hTorth⟩ := exists_ker_orth_linearIsometryEquiv_of_specMult_eq hcos.specMult_eq
  let KW := LinearMap.ker (W.toSymmKernel.integralCLM : Lp ℝ 2 μ₂ →ₗ[ℝ] Lp ℝ 2 μ₂)
  let KU := LinearMap.ker (U.toSymmKernel.integralCLM : Lp ℝ 2 μ₁ →ₗ[ℝ] Lp ℝ 2 μ₁)
  have _ : CompleteSpace KW :=
    (ContinuousLinearMap.isClosed_ker W.toSymmKernel.integralCLM).completeSpace_coe
  have _ : CompleteSpace KU :=
    (ContinuousLinearMap.isClosed_ker U.toSymmKernel.integralCLM).completeSpace_coe
  let T : Lp ℝ 2 μ₂ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₁ := glueOrthogonalLinearIsometryEquiv KU KW Tker Torth
  refine ⟨T, ContinuousLinearMap.ext fun x ↦ ?_⟩
  change T (W.toSymmKernel.integralCLM x) = U.toSymmKernel.integralCLM (T x)
  have hx_eq : x = KW.starProjection x + KWᗮ.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  have hTW_ker : W.toSymmKernel.integralCLM (KW.starProjection x) = 0 :=
    LinearMap.mem_ker.1 (KW.starProjection_apply_mem x)
  let v : KWᗮ := KWᗮ.orthogonalProjectionOnto x
  have hTW_x : W.toSymmKernel.integralCLM x = W.toSymmKernel.integralCLM v.val := by
    conv_lhs => rw [hx_eq, map_add, hTW_ker, zero_add]
    rfl
  let w : KWᗮ := ⟨W.toSymmKernel.integralCLM v.val,
    W.toSymmKernel.integralCLM_mem_ker_orthogonal v.val⟩
  have hTw : T w.val = (Torth w : Lp ℝ 2 μ₁) := by
    change (Tker (KW.orthogonalProjectionOnto w.val) : Lp ℝ 2 μ₁) +
      (Torth (KWᗮ.orthogonalProjectionOnto w.val) : Lp ℝ 2 μ₁) = (Torth w : Lp ℝ 2 μ₁)
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.2 w.property, map_zero, Submodule.coe_zero,
      zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w]
  have hTx : T x = (Tker (KW.orthogonalProjectionOnto x) : Lp ℝ 2 μ₁) + (Torth v : Lp ℝ 2 μ₁) :=
    rfl
  have hTU_ker : U.toSymmKernel.integralCLM (Tker (KW.orthogonalProjectionOnto x) : Lp ℝ 2 μ₁) =
      0 :=
    LinearMap.mem_ker.1 (Tker (KW.orthogonalProjectionOnto x)).property
  rw [hTW_x, show W.toSymmKernel.integralCLM v.val = w.val from rfl, hTw, hTx, map_add, hTU_ker,
    zero_add]
  exact hTorth v

end UnitaryEquivalences

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Cross-carrier positive cospectral witness**: constant half-density graphons on any two
probability spaces $(\Omega_1, \mu_1)$ and $(\Omega_2, \mu_2)$ are cospectral. -/
theorem areCospectral_const_half {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    AreCospectral (Graphon.const μ₁ ⟨1 / 2, by norm_num, by norm_num⟩)
      (Graphon.const μ₂ ⟨1 / 2, by norm_num, by norm_num⟩) :=
  (areCospectral_iff_specMult_eq _ _).2 <| funext fun lam ↦ by
    rw [SymmKernel.specMult_const_half, SymmKernel.specMult_const_half]

/-- **Cross-carrier positive cospectral witness for $K_2$**: `finiteGraphGraphonOnFin` on `Fin 2`
and `finiteGraphGraphon` on $(I, \mathrm{volume})$ are cospectral. -/
theorem areCospectral_finiteGraphGraphonOnFin_top_two :
    AreCospectral (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2)))
      (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) :=
  (areCospectral_iff_specMult_eq _ _).2 <| funext fun lam ↦ by
    rw [SymmKernel.specMult_finiteGraphGraphonOnFin_top_two,
      SymmKernel.specMult_finiteGraphGraphon_top_two]

/-- **Negative cospectrality witness (`const 0` vs `const (1 / 2)`)**: the constant zero graphon
and constant half-density graphon on any probability space are not cospectral. -/
theorem not_areCospectral_const_zero_const_half {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ¬ AreCospectral (Graphon.const μ 0) (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩) := by
  intro hcos
  have h3 := hcos.homDensity_cycleGraph_eq (le_refl 3)
  rw [homDensity_const, SimpleGraph.cycleGraph_edgeFinset_card (le_refl 3),
    homDensity_cycleGraph_const_half μ (le_refl 3)] at h3
  norm_num at h3

/-- **Negative cospectrality witness (`const (1 / 2)` vs $K_2$ step graphon)**: both graphons have
spectral radius $1 / 2$, yet are not cospectral because their triangle densities are $1 / 8$ and
$0$. -/
theorem not_areCospectral_const_half_finiteGraphGraphon_top_two :
    ¬ AreCospectral (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩)
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) := by
  intro hcos
  have h3 := hcos.homDensity_cycleGraph_eq (le_refl 3)
  rw [homDensity_cycleGraph_const_half _ (le_refl 3),
    homDensity_cycleGraph_three_finiteGraphGraphon_top_two] at h3
  norm_num at h3

/-- **Parity hypothesis-sharpness witness for `specMult_eq_of_infinite_odd_even_cycle`**:
`Graphon.const volume 0` and `finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))` agree on $t(C_k, \cdot)$
for **infinitely many odd** $k$ (every odd $k \ge 3$ gives $0 = 0$), yet they are not cospectral
(differing at $k = 4$, where $0 \neq 1 / 8$). -/
theorem infinite_odd_cycle_and_not_areCospectral_top_two :
    {k : ℕ | Odd k ∧
        homDensity (SimpleGraph.cycleGraph k) (Graphon.const (volume : Measure I) 0) =
          homDensity (SimpleGraph.cycleGraph k)
            (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2)))}.Infinite ∧
      ¬ AreCospectral (Graphon.const (volume : Measure I) 0)
          (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) := by
  refine ⟨Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 3)
      (fun a b hab ↦ by dsimp only at hab; omega) fun m ↦ ?_, fun hcos ↦ ?_⟩
  · have hk : 3 ≤ 2 * m + 3 := by omega
    have hodd : Odd (2 * m + 3) := ⟨m + 1, by ring⟩
    refine ⟨hodd, ?_⟩
    rw [homDensity_const, SimpleGraph.cycleGraph_edgeFinset_card hk,
      homDensity_cycleGraph_finiteGraphGraphon_top_two hk, hodd.neg_pow]
    norm_num
  · have h4 := hcos.homDensity_cycleGraph_eq (by decide : 3 ≤ 4)
    rw [homDensity_const, SimpleGraph.cycleGraph_edgeFinset_card (by decide : 3 ≤ 4),
      homDensity_cycleGraph_four_finiteGraphGraphon_top_two] at h4
    norm_num at h4

/-- **Kernel-isometry hypothesis-sharpness witness for `cospectral_iff_unitary_conj_of_ker_iso`**:
`finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))` on `Fin 2` and
`finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))` on $[0, 1]$ are cospectral, yet admit **no**
full-space linear isometric equivalence $L^2([0, 1]) \simeq_{\mathrm{li}} L^2(\mathrm{Fin}\,2)$
intertwining their integral operators because $\ker T_{W_{K_2}}$ is nontrivial on $[0, 1]$ and
trivial on `Fin 2`. -/
theorem areCospectral_and_not_unitary_conj_top_two :
    AreCospectral (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2)))
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) ∧
      ¬ ∃ T : Lp ℝ 2 (volume : Measure I) ≃ₗᵢ[ℝ]
            Lp ℝ 2 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))),
          (T : Lp ℝ 2 (volume : Measure I) →L[ℝ]
              Lp ℝ 2 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))) ∘L
            (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).toSymmKernel.integralCLM =
          (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).toSymmKernel.integralCLM ∘L
            (T : Lp ℝ 2 (volume : Measure I) →L[ℝ]
              Lp ℝ 2 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))) := by
  refine ⟨areCospectral_finiteGraphGraphonOnFin_top_two, fun hconj ↦ ?_⟩
  obtain ⟨-, -, ⟨Tker⟩⟩ := areCospectral_of_unitary_conj hconj
  have hν_single : ∀ i : Fin 2,
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) {i} = (2 : ENNReal)⁻¹ := fun i ↦ by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]; simp
  have hν_real : ∀ i : Fin 2,
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))).real {i} = 1 / 2 := fun i ↦ by
    simp [measureReal_def, hν_single]
  have hae_fin : ∀ {g₁ g₂ : Fin 2 → ℝ},
      g₁ =ᵐ[ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))] g₂ ↔ ∀ i, g₁ i = g₂ i := by
    refine fun {g₁ g₂} ↦ ⟨fun h i ↦ ?_, fun h ↦ ae_of_all _ h⟩
    by_contra hne
    have hmem_ne : i ∈ {x : Fin 2 | ¬ g₁ x = g₂ x} := hne
    have hle := measure_mono (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))
      (Set.singleton_subset_iff.2 hmem_ne)
    rw [ae_iff.1 h, nonpos_iff_eq_zero, hν_single] at hle; simp at hle
  let U := (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).toSymmKernel
  have hker_U_sub : Subsingleton (LinearMap.ker (U.integralCLM :
      Lp ℝ 2 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) →ₗ[ℝ]
        Lp ℝ 2 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))))) := by
    refine Subsingleton.intro fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
    have hu0_eq : ∀ w : Lp ℝ 2 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))),
        U.integralCLM w = 0 → w = 0 := fun w hw0 ↦ by
      have hact := hae_fin.1 (U.coeFn_integralCLM w)
      have hz :=
        hae_fin.1 (Lp.coeFn_zero ℝ 2 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))))
      have hw_pt : ∀ i : Fin 2, (U.integralCLM w : Fin 2 → ℝ) i = 0 := fun i ↦ by
        rw [hw0, hz i, Pi.zero_apply]
      have h0 : (1 / 2 : ℝ) * w 1 = 0 := by
        have h := (hw_pt 0).symm.trans (hact 0)
        rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two] at h
        simp only [hν_real, smul_eq_mul, U, Graphon.coe_toSymmKernel,
          finiteGraphGraphonOnFin_apply] at h
        have h' : 0 = 1 / 2 * (0 * w 0) + 1 / 2 * (1 * w 1) := by simpa using h
        linarith
      have h1 : (1 / 2 : ℝ) * w 0 = 0 := by
        have h := (hw_pt 1).symm.trans (hact 1)
        rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two] at h
        simp only [hν_real, smul_eq_mul, U, Graphon.coe_toSymmKernel,
          finiteGraphGraphonOnFin_apply] at h
        have h' : 0 = 1 / 2 * (1 * w 0) + 1 / 2 * (0 * w 1) := by simpa using h
        linarith
      refine Lp.ext (hae_fin.2 fun i ↦ ?_)
      rw [hz i, Pi.zero_apply]
      fin_cases i
      · change w 0 = 0; linarith
      · change w 1 = 0; linarith
    exact Subtype.ext
      ((hu0_eq u (LinearMap.mem_ker.1 hu)).trans (hu0_eq v (LinearMap.mem_ker.1 hv)).symm)
  let W := (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).toSymmKernel
  let q1 : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let q2 : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let g₁ : I → ℝ := (Set.Ico (0 : I) q1).indicator 1
  let g₂ : I → ℝ := (Set.Ico q1 q2).indicator 1
  let f : I → ℝ := g₁ - g₂
  have hmf : Measurable f :=
    (measurable_const.indicator measurableSet_Ico).sub
      (measurable_const.indicator measurableSet_Ico)
  have hmem_f : MemLp f 2 (volume : Measure I) :=
    MemLp.of_bound hmf.aestronglyMeasurable 2 (.of_forall fun x ↦ by
      simp only [f, g₁, g₂, Pi.sub_apply, Set.indicator_apply, Pi.one_apply, Real.norm_eq_abs]
      split_ifs <;> norm_num)
  let w₀ : Lp ℝ 2 (volume : Measure I) := hmem_f.toLp f
  have hint_f : ∫ y : I, f y ∂(volume : Measure I) = 0 := by
    have hsub_eq : ∫ y : I, f y ∂(volume : Measure I) =
        (∫ y : I, g₁ y ∂(volume : Measure I)) - ∫ y : I, g₂ y ∂(volume : Measure I) :=
      integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ico)
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ico)
    have hi₁ : ∫ y : I, g₁ y ∂(volume : Measure I) =
        (volume : Measure I).real (Set.Ico (0 : I) q1) := integral_indicator_one measurableSet_Ico
    have hi₂ : ∫ y : I, g₂ y ∂(volume : Measure I) =
        (volume : Measure I).real (Set.Ico q1 q2) := integral_indicator_one measurableSet_Ico
    rw [hsub_eq, hi₁, hi₂, measureReal_def, measureReal_def, unitInterval.volume_Ico,
      unitInterval.volume_Ico]
    norm_num [q1, q2]
  have hw₀_ker : w₀ ∈
      LinearMap.ker (W.integralCLM : Lp ℝ 2 (volume : Measure I) →ₗ[ℝ]
        Lp ℝ 2 (volume : Measure I)) := by
    rw [LinearMap.mem_ker]
    refine W.integralCLM_eq_iff.2 ?_
    have hcell0 : TauCeti.unitInterval.cellIdx 2 (0 : I) = 0 := by
      rw [TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by decide : 0 + 1 < 2)]; norm_num
    have hpt : ∀ (x y : I), W x y * f y = W x 0 * f y := fun x y ↦ by
      by_cases hy : y ∈ Set.Ico (0 : I) q2
      · have hcelly : TauCeti.unitInterval.cellIdx 2 y = 0 := by
          rw [TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by decide : 0 + 1 < 2)]
          exact ⟨by norm_num; exact y.property.1, by simpa [← Subtype.coe_lt_coe, q2] using hy.2⟩
        simp only [W, Graphon.coe_toSymmKernel, finiteGraphGraphon_apply, hcelly, hcell0]
      · have hy1 : y ∉ Set.Ico (0 : I) q1 := fun h1 ↦
          hy ⟨h1.1, h1.2.trans_le (by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num)⟩
        have hy2 : y ∉ Set.Ico q1 q2 := fun h2 ↦
          hy ⟨(by change (0 : ℝ) ≤ 1 / 4; norm_num : (0 : I) ≤ q1).trans h2.1, h2.2⟩
        have hfy : f y = 0 := by simp [f, g₁, g₂, hy1, hy2]
        rw [hfy, mul_zero, mul_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx0
    have hae_x : (fun y : I ↦ W x y * w₀ y) =ᵐ[volume] fun y : I ↦ W x 0 * f y := by
      filter_upwards [hmem_f.coeFn_toLp] with y hy; rw [hy, hpt x y]
    rw [integral_congr_ae hae_x, integral_const_mul, hint_f, mul_zero, hx0, Pi.zero_apply]
  have hw₀_ne : w₀ ≠ 0 := fun hz ↦ by
    have hset0 : ∫ y in Set.Ico (0 : I) q1, w₀ y ∂(volume : Measure I) = 0 := by
      rw [hz]
      exact (setIntegral_congr_ae measurableSet_Ico
        ((Lp.coeFn_zero ℝ 2 (volume : Measure I)).mono fun _ h _ ↦ h)).trans (by simp)
    have hset1 : ∫ y in Set.Ico (0 : I) q1, w₀ y ∂(volume : Measure I) = 1 / 4 := by
      have hae1 : ∀ᵐ y ∂(volume : Measure I), y ∈ Set.Ico (0 : I) q1 → w₀ y = 1 := by
        filter_upwards [hmem_f.coeFn_toLp] with y hy hy_mem
        have hy2 : y ∉ Set.Ico q1 q2 := fun h2 ↦ hy_mem.2.not_ge h2.1
        rw [hy]; simp [f, g₁, g₂, hy_mem, hy2]
      rw [setIntegral_congr_ae measurableSet_Ico hae1, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, unitInterval.volume_Ico]
      norm_num [q1]
    linarith
  have hsub_W : Subsingleton
      (LinearMap.ker (W.integralCLM : Lp ℝ 2 (volume : Measure I) →ₗ[ℝ]
        Lp ℝ 2 (volume : Measure I))) :=
    Tker.toEquiv.subsingleton
  exact hw₀_ne (congrArg Subtype.val (Subsingleton.elim ⟨w₀, hw₀_ker⟩ 0))

end Witnesses

end DenseGraphLimits
