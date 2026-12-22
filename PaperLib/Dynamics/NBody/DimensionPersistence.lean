module

public import PaperLib.Dynamics.NBody.WintnerConley

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Dimension Persistence and Flat Dziobek Obstructions

Coordinate-free limit persistence of affine configuration dimension for Newtonian $N$-body central
configurations along convergent filters, unconditional persistence for simplex limits, collinear
limits, and $N \le 4$, and canonical open-conjecture predicates for general dimension persistence
and flat Dziobek configurations together with their $N \le 4$ proofs and conditional
codimension-one obstruction.

## Main declarations

- `Dynamics.exists_nontrivial_leftKer_of_tendsto_higher_dim`: upper-semicontinuity obstruction
  producing a non-affine left-kernel vector of `Dynamics.shiftedWintnerConley` at a
  lower-dimensional limit central configuration of higher-dimensional central configurations.
- `Dynamics.configDim_eq_of_tendsto_simplex`: persistence of maximal (simplex) configuration
  dimension $N - 1$ for arbitrary $N$.
- `Dynamics.configDim_eq_of_tendsto_collinear_limit`: persistence of configuration dimension
  whenever the limit central configuration is collinear (`configDim qLim ≤ 1`).
- `Dynamics.configDim_eq_of_tendsto_centralConfig_of_card_le_four`: unconditional dimension
  persistence for $N \le 4$.
- `Dynamics.DimensionPersistenceConjectureFor`, `Dynamics.dimensionPersistenceConjectureFor_def`:
  canonical open dimension-persistence conjecture for $N$-body central configurations in Euclidean
  space.
- `Dynamics.NoFlatDziobekConjectureFor`, `Dynamics.noFlatDziobekConjectureFor_def`: canonical open
  nonexistence conjecture for flat Dziobek configurations (`configDim q ≤ N - 3` and
  `(shiftedWintnerConley m q lam).rank = 1`).
- `Dynamics.dimensionPersistenceConjectureFor_of_le_four`,
  `Dynamics.noFlatDziobekConjectureFor_of_le_four`: unconditional $N \le 4$ base cases of both
  conjectures.
- `Dynamics.dimensionPersistence_codim_one_of_noFlatDziobek`: conditional codimension-one
  persistence excluding $(N - 3)$-dimensional limits of $(N - 2)$-dimensional central
  configurations under `Dynamics.NoFlatDziobekConjectureFor N`.
- `Dynamics.exists_tendsto_centralConfig_le_four_witness`,
  `Dynamics.exists_tendsto_nonCentralConfig_configDim_drop`,
  `Dynamics.exists_rank_one_square_fin_four`: non-vacuity and hypothesis-sharpness witnesses.

## References

* Alain Albouy, Antonio Carlos Fernandes, *A limit of nonplanar 5-body central configurations is
  nonplanar*, arXiv:2308.12901 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace Matrix

section HigherDimLimit

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tendsto_lam_of_tendsto_centralConfig {ι : Type*} {l : Filter ι}
    {m : ι → Fin N → ℝ} {mLim : Fin N → ℝ} {q : ι → Fin N → E} {qLim : Fin N → E}
    (hN : 2 ≤ N) (hm : Filter.Tendsto m l (nhds mLim)) (hq : Filter.Tendsto q l (nhds qLim))
    (hmLim_pos : ∀ k, 0 < mLim k) (hqLim_cf : IsCollisionFree qLim) {lam : ι → ℝ} {lamLim : ℝ}
    (hcc : ∀ᶠ κ in l, IsCentralConfigWith (m κ) (q κ) (lam κ))
    (hm_pos : ∀ᶠ κ in l, ∀ k, 0 < m κ k) (hccLim : IsCentralConfigWith mLim qLim lamLim) :
    Filter.Tendsto lam l (nhds lamLim) := by
  have hMLim := totalMass_ne_zero (by omega) hmLim_pos
  have hm_k : ∀ k, Filter.Tendsto (fun κ ↦ m κ k) l (nhds (mLim k)) :=
    fun k ↦ (continuous_apply k).continuousAt.tendsto.comp hm
  have hq_k : ∀ k, Filter.Tendsto (fun κ ↦ q κ k) l (nhds (qLim k)) :=
    fun k ↦ (continuous_apply k).continuousAt.tendsto.comp hq
  have hM : Filter.Tendsto (fun κ ↦ totalMass (m κ)) l (nhds (totalMass mLim)) := by
    simp only [totalMass_def]; exact tendsto_finsetSum Finset.univ fun k _ ↦ hm_k k
  have hbary : Filter.Tendsto (fun κ ↦ barycenter (m κ) (q κ)) l (nhds (barycenter mLim qLim)) := by
    simp only [barycenter_def]
    exact (hM.inv₀ hMLim).smul (tendsto_finsetSum Finset.univ fun k _ ↦ (hm_k k).smul (hq_k k))
  have hI : Filter.Tendsto (fun κ ↦ massNormSq (m κ) (fun k ↦ q κ k - barycenter (m κ) (q κ)))
      l (nhds (massNormSq mLim (fun k ↦ qLim k - barycenter mLim qLim))) := by
    simp only [massNormSq_eq_sum]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ (hm_k k).mul (((hq_k k).sub hbary).norm.pow 2)
  have hU : Filter.Tendsto (fun κ ↦ newtonianPotential (m κ) (q κ)) l
      (nhds (newtonianPotential mLim qLim)) := by
    simp only [newtonianPotential_def]
    refine tendsto_finsetSum _ fun p hp ↦ ?_
    exact ((hm_k p.1).mul (hm_k p.2)).div ((hq_k p.1).sub (hq_k p.2)).norm
      (hqLim_cf.norm_sub_ne_zero (Finset.mem_filter.mp hp).2.ne)
  have hILim_pos := massNormSq_recenter_pos hmLim_pos hN hqLim_cf
  have hratio : Filter.Tendsto (fun κ ↦ newtonianPotential (m κ) (q κ) /
      massNormSq (m κ) (fun k ↦ q κ k - barycenter (m κ) (q κ))) l (nhds lamLim) := by
    rw [hccLim.lam_eq_div_massNormSq hmLim_pos hN]; exact hU.div hI hILim_pos.ne'
  exact hratio.congr'
    (by filter_upwards [hcc, hm_pos] with κ hκ hmκ using (hκ.lam_eq_div_massNormSq hmκ hN).symm)

omit [InnerProductSpace ℝ E] in
private lemma tendsto_shiftedWintnerConley {ι : Type*} {l : Filter ι}
    {m : ι → Fin N → ℝ} {mLim : Fin N → ℝ} {q : ι → Fin N → E} {qLim : Fin N → E}
    {lam : ι → ℝ} {lamLim : ℝ} (hm : Filter.Tendsto m l (nhds mLim))
    (hq : Filter.Tendsto q l (nhds qLim)) (hlam : Filter.Tendsto lam l (nhds lamLim))
    (hmLim_ne : totalMass mLim ≠ 0) (hqLim_cf : IsCollisionFree qLim) :
    Filter.Tendsto (fun κ ↦ shiftedWintnerConley (m κ) (q κ) (lam κ)) l
      (nhds (shiftedWintnerConley mLim qLim lamLim)) := by
  have hm_k : ∀ k, Filter.Tendsto (fun κ ↦ m κ k) l (nhds (mLim k)) :=
    fun k ↦ (continuous_apply k).continuousAt.tendsto.comp hm
  have hq_k : ∀ k, Filter.Tendsto (fun κ ↦ q κ k) l (nhds (qLim k)) :=
    fun k ↦ (continuous_apply k).continuousAt.tendsto.comp hq
  have hM : Filter.Tendsto (fun κ ↦ totalMass (m κ)) l (nhds (totalMass mLim)) := by
    simp only [totalMass_def]; exact tendsto_finsetSum Finset.univ fun k _ ↦ hm_k k
  change Filter.Tendsto (fun κ (i j : Fin N) ↦ shiftedWintnerConley (m κ) (q κ) (lam κ) i j) l
    (nhds fun i j ↦ shiftedWintnerConley mLim qLim lamLim i j)
  rw [tendsto_pi_nhds]; intro i
  rw [tendsto_pi_nhds]; intro j
  by_cases hij : i = j
  · subst hij; simp only [shiftedWintnerConley_apply_self]
    refine Filter.Tendsto.sub ?_ (hlam.mul (tendsto_const_nhds.sub ((hm_k i).div hM hmLim_ne)))
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    exact (hm_k k).div (((hq_k i).sub (hq_k k)).norm.pow 3)
      (pow_ne_zero 3 (hqLim_cf.norm_sub_ne_zero (Finset.mem_erase.mp hk).1.symm))
  · simp only [shiftedWintnerConley_apply_ne _ _ _ hij]
    exact (hm_k i).neg.mul ((tendsto_const_nhds.div (((hq_k i).sub (hq_k j)).norm.pow 3)
      (pow_ne_zero 3 (hqLim_cf.norm_sub_ne_zero hij))).sub (hlam.div hM hmLim_ne))

/-- Upper-semicontinuity limit obstruction: a $d$-dimensional central configuration of $N \ge 2$
bodies approximated by higher-dimensional central configurations admits a non-affine left-kernel
vector of `Dynamics.shiftedWintnerConley`. -/
theorem exists_nontrivial_leftKer_of_tendsto_higher_dim {ι : Type*} {l : Filter ι} [Filter.NeBot l]
    {m : ι → Fin N → ℝ} {mLim : Fin N → ℝ} {q : ι → Fin N → E} {qLim : Fin N → E} {d : ℕ}
    (hN : 2 ≤ N) (hm : Filter.Tendsto m l (nhds mLim)) (hq : Filter.Tendsto q l (nhds qLim))
    (hm_pos : ∀ᶠ κ in l, ∀ k, 0 < m κ k) (hmLim_pos : ∀ k, 0 < mLim k)
    (hcc : ∀ᶠ κ in l, IsCentralConfig (m κ) (q κ)) (hccLim : IsCentralConfig mLim qLim)
    (hdimLim : configDim qLim = d) (hdim : ∀ᶠ κ in l, d < configDim (q κ)) :
    ∃ (lamLim : ℝ), IsCentralConfigWith mLim qLim lamLim ∧
      ∃ ζ : Fin N → ℝ, ζ ᵥ* shiftedWintnerConley mLim qLim lamLim = 0 ∧
        ¬ ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), ζ = fun i ↦ c + φ (qLim i) := by
  classical
  obtain ⟨lamLim, hlamLim⟩ := isCentralConfig_iff.mp hccLim
  let lam : ι → ℝ := fun κ ↦
    if h : IsCentralConfig (m κ) (q κ) then (isCentralConfig_iff.mp h).choose else 0
  have hcc_with : ∀ᶠ κ in l, IsCentralConfigWith (m κ) (q κ) (lam κ) := by
    filter_upwards [hcc] with κ hκ
    simp only [lam, hκ, ↓reduceDIte]; exact (isCentralConfig_iff.mp hκ).choose_spec
  have hlam := tendsto_lam_of_tendsto_centralConfig hN hm hq hmLim_pos hlamLim.isCollisionFree
    hcc_with hm_pos hlamLim
  have hZ := tendsto_shiftedWintnerConley hm hq hlam (totalMass_ne_zero (by omega) hmLim_pos)
    hlamLim.isCollisionFree
  have hrank_le : ∀ᶠ κ in l, (shiftedWintnerConley (m κ) (q κ) (lam κ)).rank ≤ N - 2 - d := by
    filter_upwards [hcc_with, hm_pos, hdim] with κ hκ hmκ hdκ
    have hle := rank_shiftedWintnerConley_add_configDim_le hmκ (by omega) hκ; omega
  have hrankLim := Matrix.rank_le_of_tendsto hZ hrank_le
  obtain ⟨κ, hκ⟩ := hdim.exists
  have hle_dim := configDim_le_card_sub_one (q κ)
  have hsum_le : (shiftedWintnerConley mLim qLim lamLim).rank + configDim qLim ≤ N - 2 := by
    rw [hdimLim]; omega
  exact ⟨lamLim, hlamLim, (exists_nontrivial_leftKer_iff hmLim_pos hN hlamLim).mpr hsum_le⟩

end HigherDimLimit

section PersistenceBaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Persistence of the maximal (simplex) configuration dimension $N - 1$: any limit central
configuration of $N$-body central configurations of dimension $N - 1$ is equilateral and therefore
also has affine dimension $N - 1$. -/
theorem configDim_eq_of_tendsto_simplex
    {N : ℕ} {ι : Type*} {l : Filter ι} [Filter.NeBot l]
    {m : ι → Fin N → ℝ} {mLim : Fin N → ℝ}
    {q : ι → Fin N → E} {qLim : Fin N → E}
    (hm_pos : ∀ᶠ κ in l, ∀ k, 0 < m κ k)
    (hcc : ∀ᶠ κ in l, IsCentralConfig (m κ) (q κ))
    (hq : Filter.Tendsto q l (nhds qLim))
    (hccLim : IsCentralConfig mLim qLim)
    (hdim : ∀ᶠ κ in l, configDim (q κ) = N - 1) :
    configDim qLim = N - 1 := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · have hle := configDim_le_card_sub_one qLim; omega
  · have heq_ev : ∀ᶠ κ in l, ∀ i j k r : Fin N,
        i ≠ j → k ≠ r → ‖q κ i - q κ j‖ = ‖q κ k - q κ r‖ := by
      filter_upwards [hcc, hm_pos, hdim] with κ hccκ hmκ hdκ
      obtain ⟨lamκ, hccκ'⟩ := isCentralConfig_iff.mp hccκ
      have hrank_le := rank_shiftedWintnerConley_add_configDim_le hmκ (by omega) hccκ'
      have hrank0 : (shiftedWintnerConley (m κ) (q κ) lamκ).rank = 0 := by omega
      exact (shiftedWintnerConley_eq_zero_iff_equilateral hmκ hccκ').mp
        (Matrix.rank_eq_zero_iff.mp hrank0)
    have heqLim : ∀ i j k r : Fin N, i ≠ j → k ≠ r →
        ‖qLim i - qLim j‖ = ‖qLim k - qLim r‖ := fun i j k r hij hkr ↦ by
      have hq_t : ∀ a : Fin N, Filter.Tendsto (fun κ ↦ q κ a) l (nhds (qLim a)) :=
        fun a ↦ (continuous_apply a).continuousAt.tendsto.comp hq
      exact tendsto_nhds_unique ((hq_t i).sub (hq_t j)).norm
        (((hq_t k).sub (hq_t r)).norm.congr'
          (heq_ev.mono fun κ hκ ↦ (hκ i j k r hij hkr).symm))
    exact configDim_eq_of_equilateral hccLim.isCollisionFree heqLim

/-- Collinear limit persistence for arbitrary $N$: if a convergent family of $d$-dimensional
positive-mass $N$-body central configurations converges to a positive-mass central configuration
with `configDim qLim ≤ 1`, then `configDim qLim = d`. -/
theorem configDim_eq_of_tendsto_collinear_limit
    {N : ℕ} {ι : Type*} {l : Filter ι} [Filter.NeBot l]
    {m : ι → Fin N → ℝ} {mLim : Fin N → ℝ}
    {q : ι → Fin N → E} {qLim : Fin N → E} {d : ℕ}
    (hm : Filter.Tendsto m l (nhds mLim))
    (hq : Filter.Tendsto q l (nhds qLim))
    (hm_pos : ∀ᶠ κ in l, ∀ k, 0 < m κ k)
    (hmLim_pos : ∀ k, 0 < mLim k)
    (hcc : ∀ᶠ κ in l, IsCentralConfig (m κ) (q κ))
    (hccLim : IsCentralConfig mLim qLim)
    (hdim : ∀ᶠ κ in l, configDim (q κ) = d)
    (hcol : configDim qLim ≤ 1) :
    configDim qLim = d := by
  have hle : configDim qLim ≤ d := configDim_le_of_tendsto hq (hdim.mono fun _ h ↦ h.le)
  obtain ⟨κ₀, hκ₀⟩ := hdim.exists
  have hd_le : d ≤ N - 1 := hκ₀ ▸ configDim_le_card_sub_one (q κ₀)
  by_contra hne
  have hlt : configDim qLim < d := lt_of_le_of_ne hle hne
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · omega
  · have hdim_gt : ∀ᶠ κ in l, configDim qLim < configDim (q κ) :=
      hdim.mono fun _ h ↦ by omega
    obtain ⟨lamLim, hccLim', ζ, hζ_ker, hζ_not⟩ :=
      exists_nontrivial_leftKer_of_tendsto_higher_dim hN2 hm hq hm_pos hmLim_pos hcc hccLim rfl
        hdim_gt
    exact hζ_not (not_exists_nontrivial_leftKer_of_collinear hmLim_pos (by omega) hccLim' hcol ζ
      hζ_ker)

/-- Unconditional dimension persistence for $N \le 4$: a convergent family of $d$-dimensional
positive-mass $N$-body central configurations converging to a positive-mass central configuration
has limit affine dimension $d$. -/
theorem configDim_eq_of_tendsto_centralConfig_of_card_le_four
    {N : ℕ} (hN : N ≤ 4) {ι : Type*} {l : Filter ι} [Filter.NeBot l]
    {m : ι → Fin N → ℝ} {mLim : Fin N → ℝ}
    {q : ι → Fin N → E} {qLim : Fin N → E} {d : ℕ}
    (hm : Filter.Tendsto m l (nhds mLim))
    (hq : Filter.Tendsto q l (nhds qLim))
    (hm_pos : ∀ᶠ κ in l, ∀ k, 0 < m κ k)
    (hmLim_pos : ∀ k, 0 < mLim k)
    (hcc : ∀ᶠ κ in l, IsCentralConfig (m κ) (q κ))
    (hccLim : IsCentralConfig mLim qLim)
    (hdim : ∀ᶠ κ in l, configDim (q κ) = d) :
    configDim qLim = d := by
  have hle : configDim qLim ≤ d := configDim_le_of_tendsto hq (hdim.mono fun _ h ↦ h.le)
  obtain ⟨κ₀, hκ₀⟩ := hdim.exists
  have hd_le : d ≤ N - 1 := hκ₀ ▸ configDim_le_card_sub_one (q κ₀)
  by_cases hcol : configDim qLim ≤ 1
  · exact configDim_eq_of_tendsto_collinear_limit hm hq hm_pos hmLim_pos hcc hccLim hdim hcol
  · by_cases hlt : configDim qLim < d
    · have hd_eq : d = N - 1 := by omega
      have hdim' := configDim_eq_of_tendsto_simplex hm_pos hcc hq hccLim
        (by simpa [hd_eq] using hdim)
      omega
    · omega

end PersistenceBaseCases

section OpenConjectures

/-- Open dimension-persistence conjecture for $N$-body central configurations in Euclidean space:
every convergent sequence of positive-mass $N$-body central configurations of affine dimension $d$
in $\mathbb{R}^p$ converging to a positive-mass $N$-body central configuration has limit dimension
$d$ (true for $N \le 5$, false in general for large $N$, and open in low $N \ge 6$). -/
@[expose] def DimensionPersistenceConjectureFor (N : ℕ) : Prop :=
  ∀ (p d : ℕ) (m : ℕ → Fin N → ℝ) (mLim : Fin N → ℝ)
    (q : ℕ → Fin N → EuclideanSpace ℝ (Fin p))
    (qLim : Fin N → EuclideanSpace ℝ (Fin p)),
    Filter.Tendsto m Filter.atTop (nhds mLim) →
    Filter.Tendsto q Filter.atTop (nhds qLim) →
    (∀ n k, 0 < m n k) → (∀ k, 0 < mLim k) →
    (∀ n, IsCentralConfig (m n) (q n)) → IsCentralConfig mLim qLim →
    (∀ n, configDim (q n) = d) → configDim qLim = d

/-- Definitional expansion of `Dynamics.DimensionPersistenceConjectureFor`. -/
lemma dimensionPersistenceConjectureFor_def (N : ℕ) :
    DimensionPersistenceConjectureFor N =
      (∀ (p d : ℕ) (m : ℕ → Fin N → ℝ) (mLim : Fin N → ℝ)
        (q : ℕ → Fin N → EuclideanSpace ℝ (Fin p))
        (qLim : Fin N → EuclideanSpace ℝ (Fin p)),
        Filter.Tendsto m Filter.atTop (nhds mLim) →
        Filter.Tendsto q Filter.atTop (nhds qLim) →
        (∀ n k, 0 < m n k) → (∀ k, 0 < mLim k) →
        (∀ n, IsCentralConfig (m n) (q n)) → IsCentralConfig mLim qLim →
        (∀ n, configDim (q n) = d) → configDim qLim = d) := rfl

/-- Open nonexistence conjecture for flat Dziobek configurations of $N$ bodies: no positive-mass
$N$-body central configuration in $\mathbb{R}^p$ has `configDim q ≤ N - 3` and
`(shiftedWintnerConley m q lam).rank = 1` (proved for $N \le 5$ and open for $N \ge 6$). -/
@[expose] def NoFlatDziobekConjectureFor (N : ℕ) : Prop :=
  ∀ (p : ℕ) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin p)) (lam : ℝ),
    (∀ k, 0 < m k) → IsCentralConfigWith m q lam → configDim q ≤ N - 3 →
    (shiftedWintnerConley m q lam).rank ≠ 1

/-- Definitional expansion of `Dynamics.NoFlatDziobekConjectureFor`. -/
lemma noFlatDziobekConjectureFor_def (N : ℕ) :
    NoFlatDziobekConjectureFor N =
      (∀ (p : ℕ) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin p)) (lam : ℝ),
        (∀ k, 0 < m k) → IsCentralConfigWith m q lam → configDim q ≤ N - 3 →
        (shiftedWintnerConley m q lam).rank ≠ 1) := rfl

/-- Unconditional base cases of `Dynamics.DimensionPersistenceConjectureFor` for $N \le 4$. -/
theorem dimensionPersistenceConjectureFor_of_le_four {N : ℕ} (hN : N ≤ 4) :
    DimensionPersistenceConjectureFor N := by
  intro p d m mLim q qLim hm hq hm_pos hmLim_pos hcc hccLim hdim
  exact configDim_eq_of_tendsto_centralConfig_of_card_le_four hN hm hq
    (.of_forall hm_pos) hmLim_pos (.of_forall hcc) hccLim (.of_forall hdim)

/-- Unconditional base cases of `Dynamics.NoFlatDziobekConjectureFor` for $N \le 4$. -/
theorem noFlatDziobekConjectureFor_of_le_four {N : ℕ} (hN : N ≤ 4) :
    NoFlatDziobekConjectureFor N := by
  intro p m q lam hm hq hdim
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [Subsingleton.elim (shiftedWintnerConley m q lam) 0, Matrix.rank_zero]; decide
  · rcases eq_or_lt_of_le (show 1 ≤ N from hpos) with rfl | h2
    · have hle := rank_shiftedWintnerConley_add_configDim_le hm (by omega) hq
      omega
    · rcases Nat.lt_or_eq_of_le hN with hlt4 | rfl
      · have hdim0 : configDim q = 0 := by omega
        have h01 : q ⟨0, by omega⟩ = q ⟨1, by omega⟩ :=
          configDim_eq_zero_iff.mp hdim0 ⟨0, by omega⟩ ⟨1, by omega⟩
        exact False.elim (hq.isCollisionFree.ne (Fin.ext_iff.not.mpr (by simp)) h01)
      · have hrank := rank_shiftedWintnerConley_of_collinear hm (by omega) hq hdim
        omega

/-- Conditional codimension-one dimension persistence: for $N \ge 3$, assuming
`Dynamics.NoFlatDziobekConjectureFor N`, an $(N - 3)$-dimensional positive-mass $N$-body central
configuration cannot be the limit of $(N - 2)$-dimensional positive-mass central configurations. -/
theorem dimensionPersistence_codim_one_of_noFlatDziobek {N p : ℕ} (hN : 3 ≤ N)
    (hno : NoFlatDziobekConjectureFor N)
    {ι : Type*} {l : Filter ι} [Filter.NeBot l]
    {m : ι → Fin N → ℝ} {mLim : Fin N → ℝ}
    {q : ι → Fin N → EuclideanSpace ℝ (Fin p)} {qLim : Fin N → EuclideanSpace ℝ (Fin p)}
    (hm : Filter.Tendsto m l (nhds mLim))
    (hq : Filter.Tendsto q l (nhds qLim))
    (hm_pos : ∀ᶠ κ in l, ∀ k, 0 < m κ k)
    (hmLim_pos : ∀ k, 0 < mLim k)
    (hcc : ∀ᶠ κ in l, IsCentralConfig (m κ) (q κ))
    (hccLim : IsCentralConfig mLim qLim)
    (hdim : ∀ᶠ κ in l, configDim (q κ) = N - 2) :
    configDim qLim ≠ N - 3 := by
  intro hdimLim
  have hdim_gt : ∀ᶠ κ in l, configDim qLim < configDim (q κ) := hdim.mono fun _ h ↦ by omega
  obtain ⟨lamLim, hccLim', ζ, hζ_ker, hζ_not⟩ :=
    exists_nontrivial_leftKer_of_tendsto_higher_dim (by omega) hm hq hm_pos hmLim_pos hcc hccLim
      rfl hdim_gt
  have hsum :=
    (exists_nontrivial_leftKer_iff hmLim_pos (by omega) hccLim').mp ⟨ζ, hζ_ker, hζ_not⟩
  have hrank_le : (shiftedWintnerConley mLim qLim lamLim).rank ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos (shiftedWintnerConley mLim qLim lamLim).rank with hrank0 | hpos
  · have heq := (shiftedWintnerConley_eq_zero_iff_equilateral hmLim_pos hccLim').mp
      (Matrix.rank_eq_zero_iff.mp hrank0)
    have hdim_full := configDim_eq_of_equilateral hccLim'.isCollisionFree heq
    omega
  · have hrank1 : (shiftedWintnerConley mLim qLim lamLim).rank = 1 := by omega
    exact hno p mLim qLim lamLim hmLim_pos hccLim' hdimLim.le hrank1

end OpenConjectures

section Witnesses

private lemma exists_unit_vec_dp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : ∃ v : E, ‖v‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

private lemma isCentralConfigWith_euler_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    IsCentralConfigWith (fun _ : Fin 3 ↦ (1 : ℝ)) ![-v, 0, v] (5 / 4) := by
  let m : Fin 3 → ℝ := fun _ ↦ 1
  let q : Fin 3 → E := ![-v, 0, v]
  have h01 : ‖q 0 - q 1‖ = 1 := by simp [q, hv]
  have h12 : ‖q 1 - q 2‖ = 1 := by simp [q, hv]
  have h02 : ‖q 0 - q 2‖ = 2 := by
    rw [show q 0 - q 2 = -((2 : ℝ) • v) by simp [q]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg zero_le_two, hv, mul_one]
  have h10 : ‖q 1 - q 0‖ = 1 := (norm_sub_rev _ _).trans h01
  have h21 : ‖q 2 - q 1‖ = 1 := (norm_sub_rev _ _).trans h12
  have h20 : ‖q 2 - q 0‖ = 2 := (norm_sub_rev _ _).trans h02
  have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun a b hab h ↦ by
    have h0 : ‖q a - q b‖ = 0 := by rw [h, sub_self, norm_zero]
    fin_cases a <;> fin_cases b <;> simp_all [norm_sub_rev]
  refine isCentralConfigWith_iff.mpr ⟨hcf, fun k ↦ ?_⟩
  rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three,
    show barycenter m q = 0 by rw [barycenter_def, Fin.sum_univ_three]; simp [m, q], sub_zero]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    [rw [h01, h02]; rw [h10, h12]; rw [h20, h21]] <;>
    dsimp [m, q] <;> norm_num <;> module

private lemma configDim_euler_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) : configDim (![-v, 0, v] : Fin 3 → E) = 1 := by
  let q : Fin 3 → E := ![-v, 0, v]
  have hcol : configDim q ≤ 1 := by
    rw [configDim_le_one_iff, collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, v, ?_⟩; rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨-1, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
    · exact ⟨1, by simp [q]⟩
  have hne0 : configDim q ≠ 0 := by
    intro h0
    have heq := configDim_eq_zero_iff.mp h0 0 1
    have hv0 : v = 0 := by simpa [q] using heq
    have : (1 : ℝ) = 0 := by simpa [hv0] using hv.symm
    norm_num at this
  change configDim q = 1
  omega

/-- Non-vacuity witness for `Dynamics.configDim_eq_of_tendsto_centralConfig_of_card_le_four` on
any nontrivial real inner-product space via the symmetric collinear Euler three-body central
configuration. -/
theorem exists_tendsto_centralConfig_le_four_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (m : ℕ → Fin 3 → ℝ) (mLim : Fin 3 → ℝ) (q : ℕ → Fin 3 → E) (qLim : Fin 3 → E),
      Filter.Tendsto m Filter.atTop (nhds mLim) ∧
      Filter.Tendsto q Filter.atTop (nhds qLim) ∧
      (∀ n k, 0 < m n k) ∧ (∀ k, 0 < mLim k) ∧
      (∀ n, IsCentralConfig (m n) (q n)) ∧ IsCentralConfig mLim qLim ∧
      (∀ n, configDim (q n) = 1) ∧ configDim qLim = 1 := by
  obtain ⟨v, hv⟩ := exists_unit_vec_dp (E := E)
  let m₀ : Fin 3 → ℝ := fun _ ↦ 1
  let q₀ : Fin 3 → E := ![-v, 0, v]
  have hcc : IsCentralConfig m₀ q₀ := (isCentralConfigWith_euler_three hv).isCentralConfig
  have hdim : configDim q₀ = 1 := configDim_euler_three hv
  refine ⟨fun _ ↦ m₀, m₀, fun _ ↦ q₀, q₀, tendsto_const_nhds, tendsto_const_nhds,
    fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ hcc, hcc, fun _ ↦ hdim,
    configDim_eq_of_tendsto_centralConfig_of_card_le_four (by omega)
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ m₀) Filter.atTop (nhds m₀))
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ q₀) Filter.atTop (nhds q₀))
      (.of_forall fun _ _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
      (.of_forall fun _ ↦ hcc) hcc (.of_forall fun _ ↦ hdim)⟩

/-- Hypothesis-sharpness witness showing that centrality of the approximating sequence cannot be
omitted in `Dynamics.DimensionPersistenceConjectureFor` or
`Dynamics.configDim_eq_of_tendsto_centralConfig_of_card_le_four`: a convergent sequence of
collision-free planar $3$-body configurations in $\mathbb{R}^2$ converges to a collinear Euler
central configuration, dropping configuration dimension from $2$ to $1$. -/
theorem exists_tendsto_nonCentralConfig_configDim_drop :
    ∃ (m : ℕ → Fin 3 → ℝ) (mLim : Fin 3 → ℝ)
      (q : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (qLim : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      Filter.Tendsto m Filter.atTop (nhds mLim) ∧
      Filter.Tendsto q Filter.atTop (nhds qLim) ∧
      (∀ n k, 0 < m n k) ∧ (∀ k, 0 < mLim k) ∧
      (∀ n, IsCollisionFree (q n)) ∧ IsCentralConfig mLim qLim ∧
      (∀ n, configDim (q n) = 2) ∧ configDim qLim ≠ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ := b 0; let e₁ := b 1
  have he0_norm : ‖e₀‖ = 1 := b.orthonormal.1 0
  let m₀ : Fin 3 → ℝ := fun _ ↦ 1
  let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let q : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun n ↦ ![-e₀, c n • e₁, e₀]
  let qLim : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![-e₀, 0, e₀]
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  have hc_tend : Filter.Tendsto c Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hq_tend : Filter.Tendsto q Filter.atTop (nhds qLim) := by
    rw [tendsto_pi_nhds]; intro i
    fin_cases i
    · exact tendsto_const_nhds
    · simpa [q, qLim] using hc_tend.smul_const e₁
    · exact tendsto_const_nhds
  have hcf : ∀ n, IsCollisionFree (q n) := fun n ↦ isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have hb : e₀ 0 = 1 ∧ e₀ 1 = 0 ∧ e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₀, e₁, b]
    have h01 : q n 0 ≠ q n 1 := fun h ↦ by
      have hv := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp [q, hb] at hv
    have h02 : q n 0 ≠ q n 2 := fun h ↦ by
      have hv := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp [q, hb] at hv; linarith
    have h12 : q n 1 ≠ q n 2 := fun h ↦ by
      have hv := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp [q, hb] at hv
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact h01 heq | exact h01 heq.symm
      | exact h02 heq | exact h02 heq.symm
      | exact h12 heq | exact h12 heq.symm
  have hdim_n : ∀ n, configDim (q n) = 2 := fun n ↦ by
    apply le_antisymm (configDim_le_card_sub_one (q n))
    let V := vectorSpan ℝ (Set.range (q n))
    have hfin_V : Module.Finite ℝ V := Module.Finite.iff_fg.mpr <| by
      change (vectorSpan ℝ (Set.range (q n))).FG
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ (q n) 0]
      exact Submodule.fg_span (Set.finite_range _)
    have hmem0 : (2 : ℝ) • e₀ ∈ V := by
      have hv : q n 2 - q n 0 = (2 : ℝ) • e₀ := by simp [q]; module
      rw [← hv]
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self 2) (Set.mem_range_self 0)
    have hmem1 : e₀ + c n • e₁ ∈ V := by
      have hv : q n 1 - q n 0 = e₀ + c n • e₁ := by simp [q]; module
      rw [← hv]
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 0)
    have hind : LinearIndependent ℝ ![(2 : ℝ) • e₀, e₀ + c n • e₁] := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ha
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ha
      have hb : e₀ 0 = 1 ∧ e₀ 1 = 0 ∧ e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₀, e₁, b]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hb] at h0 h1
      have ha1 : a 1 = 0 := by
        have hmul : a 1 * c n = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_right (hc_pos n).ne'
      have ha0 : a 0 = 0 := by linarith
      fin_cases i <;> assumption
    have hle : Submodule.span ℝ (Set.range ![(2 : ℝ) • e₀, e₀ + c n • e₁]) ≤ V := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    have hsp : Module.finrank ℝ (Submodule.span ℝ (Set.range ![(2 : ℝ) • e₀, e₀ + c n • e₁])) =
        2 := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    calc 2 = Module.finrank ℝ (Submodule.span ℝ (Set.range ![(2 : ℝ) • e₀, e₀ + c n • e₁])) :=
        hsp.symm
      _ ≤ configDim (q n) := by rw [configDim_def]; exact Submodule.finrank_mono hle
  have hdimLim : configDim qLim = 1 := configDim_euler_three he0_norm
  exact ⟨fun _ ↦ m₀, m₀, q, qLim, tendsto_const_nhds, hq_tend,
    fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hcf,
    (isCentralConfigWith_euler_three he0_norm).isCentralConfig, hdim_n, by omega⟩

/-- Sharpness witness for `Dynamics.NoFlatDziobekConjectureFor`: at $N = 4$, the unit square
central configuration in $\mathbb{R}^2$ has `configDim q = 2 = N - 2` and
`(shiftedWintnerConley m q lam).rank = 1`, showing that the threshold `configDim q ≤ N - 3` in
`Dynamics.NoFlatDziobekConjectureFor` is sharp. -/
theorem exists_rank_one_square_fin_four :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      (∀ k, 0 < m k) ∧ IsCentralConfigWith m q lam ∧ configDim q = 2 ∧
        (shiftedWintnerConley m q lam).rank = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ := b 0; let e₁ := b 1
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, -e₀, -e₁]
  let m : Fin 4 → ℝ := fun _ ↦ 1
  let lam : ℝ := 1 / Real.sqrt 2 + 1 / 4
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have hnorm_sq : ∀ i j : Fin 4, i ≠ j →
      ‖q i - q j‖ ^ 2 = if (i.val + j.val) % 2 = 0 then 4 else 2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> try exact absurd rfl hij
    all_goals
      rw [← real_inner_self_eq_norm_sq]
      simp only [Fin.isValue, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_neg_eq_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_neg_left, inner_neg_right, he₀_sq, he₁_sq, h01, h10]; norm_num
  have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun i j hij h ↦ by
    have hsq := hnorm_sq i j hij; rw [h, sub_self, norm_zero] at hsq
    split_ifs at hsq <;> norm_num at hsq
  have hbary : barycenter m q = 0 := by
    simp only [barycenter_def, totalMass_def, m, Fin.sum_univ_four, one_smul, q,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show e₀ + e₁ + -e₀ + -e₁ = 0 by abel, smul_zero]
  have hd : ∀ i j : Fin 4, ‖q i - q j‖ =
      if i = j then 0 else if (i.val + j.val) % 2 = 0 then 2 else Real.sqrt 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]; rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq i j hij]
      split_ifs <;> [rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; rfl]
  have hsq2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt zero_le_two, mul_comm]
  have hcc : IsCentralConfigWith m q lam := by
    refine isCentralConfigWith_iff.mpr ⟨hcf, fun k ↦ ?_⟩
    rw [hbary, sub_zero, newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four]
    fin_cases k <;> [skip; skip; skip; skip]
    all_goals
      simp only [Fin.isValue, m, hd, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsq2_3, lam]
      module
  have hdim : configDim q = 2 := by
    let S := Submodule.span ℝ (Set.range ![e₀, e₁])
    have hmem : ∀ k : Fin 4, q k ∈ S := fun k ↦ by
      fin_cases k <;> [exact Submodule.subset_span ⟨0, rfl⟩; exact Submodule.subset_span ⟨1, rfl⟩;
        exact S.neg_mem (Submodule.subset_span ⟨0, rfl⟩);
        exact S.neg_mem (Submodule.subset_span ⟨1, rfl⟩)]
    have hle_top : vectorSpan ℝ (Set.range q) ≤ S := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      dsimp only; rw [vsub_eq_sub]; exact S.sub_mem (hmem i) (hmem j)
    have hupper : configDim q ≤ 2 := by
      rw [configDim_def]
      exact (Submodule.finrank_mono hle_top).trans
        ((finrank_span_le_card (Set.range ![e₀, e₁])).trans (by
          simpa using Fintype.card_range_le ![e₀, e₁]))
    let V := vectorSpan ℝ (Set.range q)
    have hfin_V : Module.Finite ℝ V := Module.Finite.iff_fg.mpr <| by
      change (vectorSpan ℝ (Set.range q)).FG
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ q 0]
      exact Submodule.fg_span (Set.finite_range _)
    have h0_mem : (2 : ℝ) • e₀ ∈ V := by
      have hv : q 0 - q 2 = (2 : ℝ) • e₀ := by simp [q]; module
      rw [← hv]; exact vsub_mem_vectorSpan ℝ (Set.mem_range_self 0) (Set.mem_range_self 2)
    have h1_mem : (2 : ℝ) • e₁ ∈ V := by
      have hv : q 1 - q 3 = (2 : ℝ) • e₁ := by simp [q]; module
      rw [← hv]; exact vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 3)
    have hind : LinearIndependent ℝ ![(2 : ℝ) • e₀, (2 : ℝ) • e₁] := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ha
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ha
      have hb : e₀ 0 = 1 ∧ e₀ 1 = 0 ∧ e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₀, e₁, b]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hb] at h0 h1
      have ha0 : a 0 = 0 := by linarith
      have ha1 : a 1 = 0 := by linarith
      fin_cases i <;> assumption
    have hlower : 2 ≤ configDim q := by
      have hsub : Submodule.span ℝ (Set.range ![(2 : ℝ) • e₀, (2 : ℝ) • e₁]) ≤ V := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
      have hsp : Module.finrank ℝ (Submodule.span ℝ (Set.range ![(2 : ℝ) • e₀, (2 : ℝ) • e₁])) =
          2 := by
        rw [finrank_span_eq_card hind, Fintype.card_fin]
      calc 2 = Module.finrank ℝ (Submodule.span ℝ (Set.range ![(2 : ℝ) • e₀, (2 : ℝ) • e₁])) :=
          hsp.symm
        _ ≤ configDim q := by rw [configDim_def]; exact Submodule.finrank_mono hsub
    omega
  have hrank : (shiftedWintnerConley m q lam).rank = 1 := by
    let u : Fin 4 → ℝ := ![1, -1, 1, -1]
    let s : ℝ := 1 / (4 * Real.sqrt 2) - 1 / 16
    have hs_pos : 0 < s := by
      have hsq2_lt : Real.sqrt 2 < 4 := by
        nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      have hmul_pos : 0 < 4 * Real.sqrt 2 := by positivity
      dsimp [s]; rw [sub_pos, div_lt_div_iff₀ (by norm_num) hmul_pos]; linarith
    have hM : totalMass m = 4 := by simp [m, totalMass_def]
    have hM_ne : totalMass m ≠ 0 := by rw [hM]; norm_num
    have hZ_eq : shiftedWintnerConley m q lam = s • Matrix.vecMulVec u u := by
      have hsq2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [shiftedWintnerConley_apply_self_eq_sum hM_ne,
          Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
        fin_cases i <;>
          simp only [Fin.isValue, m, hM, hd, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
            sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), div_zero, Matrix.smul_apply,
            Matrix.vecMulVec_apply, smul_eq_mul, u, lam, s] <;>
          norm_num <;>
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne'] <;>
          nlinarith [hsq2_2, hsq2_3]
      · rw [shiftedWintnerConley_apply_ne m q lam hij]
        fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        all_goals
          simp only [m, hM, hd, ↓reduceIte, Matrix.smul_apply, Matrix.vecMulVec_apply,
            smul_eq_mul, u, lam, s]
          norm_num
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
          nlinarith [hsq2_2, hsq2_3]
    have hmulVec : ∀ w : Fin 4 → ℝ,
        (shiftedWintnerConley m q lam) *ᵥ w = (s * dotProduct u w) • u := by
      intro w; ext i
      simp only [hZ_eq, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Pi.smul_apply, Fin.sum_univ_four]
      ring
    have hrange : LinearMap.range (shiftedWintnerConley m q lam).mulVecLin =
        Submodule.span ℝ {u} := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩; change (shiftedWintnerConley m q lam) *ᵥ w ∈ _
        rw [hmulVec]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨(1 / (4 * s)) • u, ?_⟩
        change (shiftedWintnerConley m q lam) *ᵥ ((1 / (4 * s)) • u) = u
        rw [hmulVec]
        have huu : dotProduct u u = 4 := by simp [dotProduct, Fin.sum_univ_four, u]; norm_num
        rw [dotProduct_smul, smul_eq_mul, huu]
        have hcoef : s * (1 / (4 * s) * 4) = 1 := by field_simp [hs_pos.ne']
        rw [hcoef, one_smul]
    have hu_ne : u ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [u] at this
    rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_span_singleton hu_ne]
  exact ⟨m, q, lam, fun _ ↦ zero_lt_one, hcc, hdim, hrank⟩

end Witnesses

end Dynamics
