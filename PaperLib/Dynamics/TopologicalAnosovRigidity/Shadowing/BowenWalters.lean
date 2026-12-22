module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic

/-!
# Two-Sided Shadowing, Canonical Coordinates, Bowen–Walters Theorem, and Shift Witnesses

This module develops two-sided pseudo-orbits and shadowing, canonical coordinates, the
Bowen–Walters equivalence between shadowing and canonical coordinates under two-sided expansivity
on compact spaces, topological Anosov homeomorphisms with their symmetries and conjugacy/power
invariances, and symbolic shift and connected-identity witnesses.

## Main declarations

- `Dynamics.IsTwoSidedPseudoOrbit`, `Dynamics.TwoSidedShadows`, `Dynamics.HasTwoSidedShadowing`,
  `Dynamics.HasCanonicalCoordinates`: two-sided pseudo-orbits, shadowing, and canonical coordinates.
- `Dynamics.hasTwoSidedShadowing_symm_iff`, `Dynamics.hasTwoSidedShadowing_pow_iff_of_compactSpace`,
  `Dynamics.hasTwoSidedShadowing_iff_of_homeomorph_compactSpace`,
  `Dynamics.hasCanonicalCoordinates_symm_iff`,
  `Dynamics.HasTwoSidedShadowing.hasCanonicalCoordinates`,
  `Dynamics.IsTwoSidedExpansive.hasTwoSidedShadowing_iff_hasCanonicalCoordinates`: symmetries,
  power and conjugacy invariances, and the Bowen–Walters equivalence.
- `Dynamics.IsTopologicalAnosov`, `Dynamics.isTopologicalAnosov_symm_iff`,
  `Dynamics.isTopologicalAnosov_iff_hasCanonicalCoordinates`, `Dynamics.isTopologicalAnosov_tfae`,
  `Dynamics.isTopologicalAnosov_pow_iff_of_compactSpace`,
  `Dynamics.isTopologicalAnosov_iff_of_homeomorph_compactSpace`: topological Anosov homeomorphisms
  and their characterizations and invariances.
- `Dynamics.hasTwoSidedShadowing_twoSidedShift`, `Dynamics.isTopologicalAnosov_twoSidedShift`,
  `Dynamics.not_isTwoSidedExpansive_refl`, `Dynamics.not_isTopologicalAnosov_refl`,
  `Dynamics.exists_nontrivial_isTopologicalAnosov`,
  `Dynamics.exists_nontrivial_not_isTopologicalAnosov`: bilateral full-shift realization and
  nontrivial positive and negative witnesses.

## References

* Mayara Antunes, Bernardo Carvalho, Margoth Tacuri, *Sensitivity, local stable/unstable sets
  and shadowing*, arXiv:2012.08894 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-! ### Two-sided pseudo-orbits, shadowing, and canonical coordinates -/

section ShadowingDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A bi-infinite sequence $\xi : \mathbb{Z} \to X$ is a two-sided $\delta$-pseudo-orbit of
$f : X \simeq_t X$ if $\delta > 0$ and $\mathrm{dist}(f(\xi_n), \xi_{n+1}) < \delta$ for all
$n \in \mathbb{Z}$. -/
def IsTwoSidedPseudoOrbit (f : X ≃ₜ X) (δ : ℝ) (ξ : ℤ → X) : Prop :=
  0 < δ ∧ ∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) < δ

/-- Definitional unfolding of `Dynamics.IsTwoSidedPseudoOrbit`. -/
lemma isTwoSidedPseudoOrbit_def (f : X ≃ₜ X) (δ : ℝ) (ξ : ℤ → X) :
    IsTwoSidedPseudoOrbit f δ ξ = (0 < δ ∧ ∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) < δ) := rfl

/-- Characterization of `Dynamics.IsTwoSidedPseudoOrbit` by positivity of `δ` and uniform one-step
errors strictly below `δ`. -/
@[simp, grind =] lemma isTwoSidedPseudoOrbit_iff {f : X ≃ₜ X} {δ : ℝ} {ξ : ℤ → X} :
    IsTwoSidedPseudoOrbit f δ ξ ↔ 0 < δ ∧ ∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) < δ := Iff.rfl

/-- A point $z \in X$ two-sided $\varepsilon$-shadows $\xi : \mathbb{Z} \to X$ under $f$ if
$\varepsilon > 0$ and $\mathrm{dist}(f^n(z), \xi_n) < \varepsilon$ for all $n \in \mathbb{Z}$. -/
def TwoSidedShadows (f : X ≃ₜ X) (ε : ℝ) (z : X) (ξ : ℤ → X) : Prop :=
  0 < ε ∧ ∀ n : ℤ, dist ((f ^ n) z) (ξ n) < ε

/-- Definitional unfolding of `Dynamics.TwoSidedShadows`. -/
lemma twoSidedShadows_def (f : X ≃ₜ X) (ε : ℝ) (z : X) (ξ : ℤ → X) :
    TwoSidedShadows f ε z ξ = (0 < ε ∧ ∀ n : ℤ, dist ((f ^ n) z) (ξ n) < ε) := rfl

/-- Characterization of `Dynamics.TwoSidedShadows` by positivity of `ε` and uniform orbit
tracking strictly within `ε`. -/
@[simp, grind =] lemma twoSidedShadows_iff {f : X ≃ₜ X} {ε : ℝ} {z : X} {ξ : ℤ → X} :
    TwoSidedShadows f ε z ξ ↔ 0 < ε ∧ ∀ n : ℤ, dist ((f ^ n) z) (ξ n) < ε := Iff.rfl

/-- A homeomorphism $f : X \simeq_t X$ has the two-sided shadowing property if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that every two-sided $\delta$-pseudo-orbit of $f$
is two-sided $\varepsilon$-shadowed by some true orbit of $f$. -/
def HasTwoSidedShadowing (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ → ∃ z : X, TwoSidedShadows f ε z ξ

/-- Definitional unfolding of `Dynamics.HasTwoSidedShadowing`. -/
lemma hasTwoSidedShadowing_def (f : X ≃ₜ X) :
    HasTwoSidedShadowing f = (∀ ε > 0, ∃ δ > 0,
      ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ → ∃ z : X, TwoSidedShadows f ε z ξ) := rfl

/-- Characterization of `Dynamics.HasTwoSidedShadowing` in terms of two-sided pseudo-orbits and
shadowing orbits. -/
@[simp, grind =] lemma hasTwoSidedShadowing_iff {f : X ≃ₜ X} :
    HasTwoSidedShadowing f ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ → ∃ z : X, TwoSidedShadows f ε z ξ := Iff.rfl

/-- Two-sided shadowing is preserved under inversion $f^{-1}$ on any pseudometric space. -/
theorem HasTwoSidedShadowing.symm {f : X ≃ₜ X} (hf : HasTwoSidedShadowing f) :
    HasTwoSidedShadowing f.symm := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hshad⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀_pos (half_pos hε), fun ξ hξ ↦ ?_⟩
  let η : ℤ → X := fun m ↦ f.symm (ξ (-m))
  have hη : IsTwoSidedPseudoOrbit f δ₀ η := ⟨hδ₀_pos, fun m ↦ by
    dsimp only [η]
    rw [f.apply_symm_apply, dist_comm, show -m = -(m + 1) + 1 by omega]
    exact (hξ.2 (-(m + 1))).trans_le (min_le_left δ₀ (ε / 2))⟩
  obtain ⟨w, -, hw⟩ := hshad η hη
  refine ⟨f w, hε, fun n ↦ ?_⟩
  rw [show (f.symm ^ n) (f w) = (f ^ (-n + 1)) w by
    rw [homeomorph_symm_zpow_apply, homeomorph_zpow_add_apply, zpow_one]]
  have h1 : dist ((f ^ (-n + 1)) w) (f.symm (ξ (n - 1))) < ε / 2 := by
    simpa only [η, show -(-n + 1) = n - 1 by omega] using hw (-n + 1)
  have h2 : dist (f.symm (ξ (n - 1))) (ξ n) < ε / 2 := by
    simpa only [sub_add_cancel] using (hξ.2 (n - 1)).trans_le (min_le_right δ₀ (ε / 2))
  linarith [dist_triangle ((f ^ (-n + 1)) w) (f.symm (ξ (n - 1))) (ξ n)]

/-- Inversion symmetry of `Dynamics.HasTwoSidedShadowing` on any pseudometric space. -/
theorem hasTwoSidedShadowing_symm_iff {f : X ≃ₜ X} :
    HasTwoSidedShadowing f.symm ↔ HasTwoSidedShadowing f :=
  ⟨fun h ↦ h.symm, HasTwoSidedShadowing.symm⟩

/-- Positive powers $f^k$ ($k > 0$) inherit two-sided shadowing from $f$. -/
theorem HasTwoSidedShadowing.pow {f : X ≃ₜ X} {k : ℕ} (hk : 0 < k)
    (hf : HasTwoSidedShadowing f) : HasTwoSidedShadowing (f ^ k) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hshad⟩ := hf ε hε
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  let η : ℤ → X := fun n ↦ (f ^ (n % (k : ℤ))) (ξ (n / (k : ℤ)))
  have hη : IsTwoSidedPseudoOrbit f δ η := ⟨hδ_pos, fun n ↦ by
    dsimp only [η]
    have hr_nonneg : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hk_pos.ne'
    have hr_lt : n % (k : ℤ) < k := Int.emod_lt_of_pos n hk_pos
    have hdiv_eq : n = n % (k : ℤ) + (k : ℤ) * (n / (k : ℤ)) :=
      (Int.emod_add_mul_ediv n (k : ℤ)).symm
    have hfstep : f ((f ^ (n % (k : ℤ))) (ξ (n / (k : ℤ)))) =
        (f ^ (n % (k : ℤ) + 1)) (ξ (n / (k : ℤ))) := by
      rw [add_comm (n % (k : ℤ)) 1, homeomorph_zpow_add_apply, zpow_one]
    rcases lt_or_eq_of_le (Int.add_one_le_of_lt hr_lt) with hlt | heq
    · have hn1 : n + 1 = (n % (k : ℤ) + 1) + (k : ℤ) * (n / (k : ℤ)) := by omega
      have hmod1 : (n + 1) % (k : ℤ) = n % (k : ℤ) + 1 := by
        rw [hn1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hlt]
      have hdiv1 : (n + 1) / (k : ℤ) = n / (k : ℤ) := by
        rw [hn1, Int.add_mul_ediv_left _ _ hk_pos.ne',
          Int.ediv_eq_zero_of_lt (by omega) hlt, zero_add]
      rw [hmod1, hdiv1, hfstep, dist_self]; exact hδ_pos
    · have hn1 : n + 1 = (k : ℤ) * (n / (k : ℤ) + 1) := by
        calc n + 1 = n % (k : ℤ) + 1 + (k : ℤ) * (n / (k : ℤ)) := by omega
          _ = (k : ℤ) + (k : ℤ) * (n / (k : ℤ)) := by rw [heq]
          _ = (k : ℤ) * (n / (k : ℤ) + 1) := by ring
      rw [hn1, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hk_pos.ne', zpow_zero,
        Homeomorph.one_apply, hfstep, heq, zpow_natCast]
      exact hξ.2 (n / (k : ℤ))⟩
  obtain ⟨z, -, hz⟩ := hshad η hη
  refine ⟨z, hε, fun q ↦ ?_⟩
  rw [← zpow_natCast, ← zpow_mul, show ξ q = η ((k : ℤ) * q) by
    dsimp only [η]
    rw [Int.mul_emod_right, zpow_zero, Homeomorph.one_apply,
      Int.mul_ediv_cancel_left _ hk_pos.ne']]
  exact hz ((k : ℤ) * q)

/-- A homeomorphism $f : X \simeq_t X$ has canonical coordinates if for every $\varepsilon > 0$
there exists $\delta > 0$ such that any two points at distance strictly less than $\delta$ satisfy
$W^s_\varepsilon(x) \cap W^u_\varepsilon(y) \neq \emptyset$. -/
def HasCanonicalCoordinates (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
    (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty

/-- Definitional unfolding of `Dynamics.HasCanonicalCoordinates`. -/
lemma hasCanonicalCoordinates_def (f : X ≃ₜ X) :
    HasCanonicalCoordinates f = (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
      (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty) := rfl

/-- Characterization of `Dynamics.HasCanonicalCoordinates` by nonempty local plaque intersections
for sufficiently close pairs of points. -/
@[simp, grind =] lemma hasCanonicalCoordinates_iff {f : X ≃ₜ X} :
    HasCanonicalCoordinates f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
      (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty := Iff.rfl

/-- Canonical coordinates are preserved under inversion $f^{-1}$. -/
theorem HasCanonicalCoordinates.symm {f : X ≃ₜ X} (hf : HasCanonicalCoordinates f) :
    HasCanonicalCoordinates f.symm := by
  intro ε hε
  obtain ⟨δ, hδ, hcc⟩ := hf ε hε
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hzs, hzu⟩ := hcc y x (dist_comm x y ▸ hxy)
  exact ⟨z, (localUnstableSet_eq_localStableSet_symm f ε x) ▸ hzu,
    (localUnstableSet_eq_localStableSet_symm f.symm ε y).symm ▸ hzs⟩

/-- Inversion symmetry of `Dynamics.HasCanonicalCoordinates`. -/
theorem hasCanonicalCoordinates_symm_iff {f : X ≃ₜ X} :
    HasCanonicalCoordinates f.symm ↔ HasCanonicalCoordinates f :=
  ⟨fun h ↦ h.symm, HasCanonicalCoordinates.symm⟩

/-- Every homeomorphism with two-sided shadowing has canonical coordinates. -/
theorem HasTwoSidedShadowing.hasCanonicalCoordinates {f : X ≃ₜ X}
    (hf : HasTwoSidedShadowing f) : HasCanonicalCoordinates f := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hshad⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀_pos (half_pos hε), fun x y hxy ↦ ?_⟩
  let ξ : ℤ → X := fun n ↦ if 0 ≤ n then (f ^ n) x else (f ^ n) y
  have hξ : IsTwoSidedPseudoOrbit f δ₀ ξ := ⟨hδ₀_pos, fun n ↦ by
    dsimp only [ξ]
    by_cases hn0 : 0 ≤ n
    · rw [ite_eq_left hn0, ite_eq_left (by omega : 0 ≤ n + 1), add_comm n 1,
        homeomorph_zpow_add_apply, zpow_one, dist_self]; exact hδ₀_pos
    · by_cases hn1 : 0 ≤ n + 1
      · obtain rfl : n = -1 := by omega
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [neg_add_cancel, zpow_zero, Homeomorph.one_apply]
        rw [show (f ^ (-1 : ℤ)) y = f.symm y by rw [← homeomorph_symm_zpow_apply, zpow_one],
          f.apply_symm_apply, dist_comm]
        exact hxy.trans_le (min_le_left δ₀ (ε / 2))
      · rw [ite_eq_right hn0, ite_eq_right hn1, add_comm n 1, homeomorph_zpow_add_apply,
          zpow_one, dist_self]; exact hδ₀_pos⟩
  obtain ⟨z, -, hz⟩ := hshad ξ hξ
  refine ⟨z, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hm := hz (m : ℤ)
    simp only [ξ, Nat.cast_nonneg, ite_true, dist_comm] at hm; linarith
  · cases m with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
      have hz0 := hz 0
      simp only [ξ, le_refl, ite_true, zpow_zero, Homeomorph.one_apply] at hz0
      linarith [dist_triangle y x z, dist_comm z x, dist_comm x y,
        hxy.trans_le (min_le_right δ₀ (ε / 2))]
    | succ m =>
      have hm := hz (-((m + 1 : ℕ) : ℤ))
      simp only [ξ, ite_eq_right (by omega : ¬(0 ≤ -((m + 1 : ℕ) : ℤ))), dist_comm] at hm
      linarith

end ShadowingDefs

/-! ### Compact power/conjugacy invariance of shadowing and the Bowen–Walters theorem -/

section CompactShadowingAndBowenWalters

private lemma exists_pos_pseudoOrbit_iterate_lt {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
      ∀ (m : ℤ) (r : ℕ), r ≤ k → dist ((⇑f)^[r] (ξ m)) (ξ (m + (r : ℤ))) < α := by
  induction k generalizing α with
  | zero =>
    refine ⟨1, zero_lt_one, fun ξ _ m r hr ↦ ?_⟩; obtain rfl := Nat.le_zero.mp hr
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, add_zero, dist_self] using hα
  | succ k ih =>
    have huc : UniformContinuous ⇑f := CompactSpace.uniformContinuous_of_continuous f.continuous
    obtain ⟨β, hβ_pos, hβ⟩ := Metric.uniformContinuous_iff.mp huc (α / 2) (half_pos hα)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := ih (lt_min hα hβ_pos)
    refine ⟨min δ₀ (α / 2), lt_min hδ₀_pos (half_pos hα), fun ξ hξ m r hr ↦ ?_⟩
    have hξ₀ : IsTwoSidedPseudoOrbit f δ₀ ξ :=
      ⟨hδ₀_pos, fun n ↦ (hξ.2 n).trans_le (min_le_left δ₀ (α / 2))⟩
    rcases Nat.of_le_succ hr with hle | rfl
    · exact (hδ₀ ξ hξ₀ m r hle).trans_le (min_le_left α β)
    · rw [Function.iterate_succ_apply']
      have h1 : dist (f ((⇑f)^[k] (ξ m))) (f (ξ (m + (k : ℤ)))) < α / 2 :=
        hβ ((hδ₀ ξ hξ₀ m k le_rfl).trans_le (min_le_right α β))
      have h2 : dist (f (ξ (m + (k : ℤ)))) (ξ (m + ((k + 1 : ℕ) : ℤ))) < α / 2 := by
        rw [show m + ((k + 1 : ℕ) : ℤ) = (m + (k : ℤ)) + 1 by omega]
        exact (hξ.2 (m + (k : ℤ))).trans_le (min_le_right δ₀ (α / 2))
      linarith [dist_triangle (f ((⇑f)^[k] (ξ m))) (f (ξ (m + (k : ℤ))))
        (ξ (m + ((k + 1 : ℕ) : ℤ)))]

private lemma exists_dist_lt_zpow_Icc_le {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    (f : M ≃ₜ M) (N : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, δ < α ∧ ∀ u v : M, dist u v < δ →
      ∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) u) ((f ^ k) v) ≤ α := by
  have hV : {q : M × M | dist q.1 q.2 ≤ α} ∈ uniformity M :=
    Metric.mem_uniformity_dist.mpr ⟨α, hα, fun {_ _} h ↦ h.le⟩
  let K_fin : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let W : Set (M × M) :=
    ⋂ k ∈ K_fin, Prod.map ⇑(f ^ k) ⇑(f ^ k) ⁻¹' {q : M × M | dist q.1 q.2 ≤ α}
  have hW : W ∈ uniformity M := (Filter.biInter_finset_mem K_fin).mpr fun k _ ↦
    (CompactSpace.uniformContinuous_of_continuous (f ^ k).continuous) hV
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_uniformity_dist.mp hW
  refine ⟨min δ' (α / 2), lt_min hδ'_pos (half_pos hα),
    (min_le_right _ _).trans_lt (half_lt_self hα), fun u v huv k hk ↦ ?_⟩
  have hmem := hδ'_sub (huv.trans_le (min_le_left _ _))
  simp only [W, Set.mem_iInter, Finset.mem_Icc, K_fin, Set.mem_preimage, Prod.map_apply,
    Set.mem_ofPred_eq] at hmem
  exact hmem k (abs_le.mp hk)

/-- On a compact pseudometric space, two-sided shadowing descends from $f^k$ ($k > 0$) to $f$. -/
theorem HasTwoSidedShadowing.of_pow {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    {k : ℕ} (hk : 0 < k) (hfk : HasTwoSidedShadowing (f ^ k)) : HasTwoSidedShadowing f := by
  intro ε hε
  obtain ⟨ε₁, hε₁_pos, _, hε₁_sub⟩ := exists_dist_lt_zpow_Icc_le f k (by positivity : 0 < ε / 3)
  obtain ⟨δ₁, hδ₁_pos, hshad⟩ := hfk ε₁ hε₁_pos
  obtain ⟨δ, hδ_pos, hstep⟩ :=
    exists_pos_pseudoOrbit_iterate_lt f k (lt_min hδ₁_pos (by positivity : 0 < ε / 3))
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  let ζ : ℤ → X := fun q ↦ ξ ((k : ℤ) * q)
  obtain ⟨z, -, hz⟩ := hshad ζ ⟨hδ₁_pos, fun q ↦ by
    dsimp only [ζ]
    rw [homeomorph_pow_eq_iterate, show (k : ℤ) * (q + 1) = (k : ℤ) * q + (k : ℤ) by ring]
    exact (hstep ξ hξ ((k : ℤ) * q) k le_rfl).trans_le (min_le_left δ₁ (ε / 3))⟩
  refine ⟨z, hε, fun n ↦ ?_⟩
  set r : ℕ := (n % (k : ℤ)).toNat
  set q : ℤ := n / (k : ℤ)
  have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  have hr_cast : (r : ℤ) = n % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hk_pos.ne')
  have hr_lt : r < k := Int.ofNat_lt.mp (hr_cast.symm ▸ Int.emod_lt_of_pos n hk_pos)
  have hn_eq : n = (r : ℤ) + (k : ℤ) * q := by rw [hr_cast, Int.emod_add_mul_ediv]
  have hfnz : (f ^ n) z = (f ^ (r : ℤ)) (((f ^ k) ^ q) z) := by
    conv_lhs => rw [hn_eq]
    rw [homeomorph_zpow_add_apply, zpow_mul, zpow_natCast f k]
  have h1 := hε₁_sub _ _ (hz q) (r : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg r)]; omega)
  have h2 : dist ((f ^ (r : ℤ)) (ξ ((k : ℤ) * q))) (ξ n) < ε / 3 := by
    rw [homeomorph_zpow_natCast_eq_iterate, show n = (k : ℤ) * q + (r : ℤ) by omega]
    exact (hstep ξ hξ ((k : ℤ) * q) r hr_lt.le).trans_le (min_le_right δ₁ (ε / 3))
  rw [hfnz]
  linarith [dist_triangle ((f ^ (r : ℤ)) (((f ^ k) ^ q) z)) ((f ^ (r : ℤ)) (ξ ((k : ℤ) * q))) (ξ n)]

/-- On a compact pseudometric space, $f^k$ ($k > 0$) has two-sided shadowing iff $f$ does. -/
theorem hasTwoSidedShadowing_pow_iff_of_compactSpace {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} {k : ℕ} (hk : 0 < k) :
    HasTwoSidedShadowing (f ^ k) ↔ HasTwoSidedShadowing f :=
  ⟨HasTwoSidedShadowing.of_pow hk, HasTwoSidedShadowing.pow hk⟩

private lemma hasTwoSidedShadowing_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Function.Semiconj e f g)
    (hg : HasTwoSidedShadowing g) : HasTwoSidedShadowing f := by
  intro ε hε
  obtain ⟨ε', hε'_pos, hε'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) ε hε
  obtain ⟨δ', hδ'_pos, hshad⟩ := hg ε' hε'_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) δ' hδ'_pos
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  let η : ℤ → Y := fun n ↦ e (ξ n)
  obtain ⟨w, -, hw⟩ := hshad η ⟨hδ'_pos, fun n ↦ by dsimp only [η]; rw [← hconj]; exact hδ (hξ.2 n)⟩
  refine ⟨e.symm w, hε, fun n ↦ ?_⟩
  have hzn : (f ^ n) (e.symm w) = e.symm ((g ^ n) w) := e.injective <| by
    have hz := semiconj_homeomorph_zpow (e := e.toEquiv) hconj n (e.symm w)
    change e ((f ^ n) (e.symm w)) = (g ^ n) (e (e.symm w)) at hz
    rw [e.apply_symm_apply, hz, e.apply_symm_apply]
  rw [hzn, show ξ n = e.symm (η n) from (e.symm_apply_apply (ξ n)).symm]
  exact hε' (hw n)

/-- On compact pseudometric spaces, two-sided shadowing is invariant under topological conjugacy. -/
theorem hasTwoSidedShadowing_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Function.Semiconj e f g) :
    HasTwoSidedShadowing f ↔ HasTwoSidedShadowing g :=
  ⟨hasTwoSidedShadowing_of_homeomorph_compactSpace
    (fun y ↦ e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])),
    hasTwoSidedShadowing_of_homeomorph_compactSpace hconj⟩

/-- **Bowen–Walters Theorem**: for a two-sided expansive homeomorphism on a compact space,
two-sided shadowing is equivalent to the existence of canonical coordinates. -/
theorem IsTwoSidedExpansive.hasTwoSidedShadowing_iff_hasCanonicalCoordinates {M : Type*}
    [PseudoMetricSpace M] [CompactSpace M] {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    HasTwoSidedShadowing f ↔ HasCanonicalCoordinates f := by
  refine ⟨HasTwoSidedShadowing.hasCanonicalCoordinates, fun hcc ε hε ↦ ?_⟩
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨1, zero_lt_one, fun ξ _ ↦ (IsEmpty.false (ξ 0)).elim⟩
  obtain ⟨c, hfc⟩ := hf
  have hc_pos : 0 < c := hfc.1
  let ε₀ : ℝ := min (c / 4) (ε / 5)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have h2ε₀_le : 2 * ε₀ ≤ c := by linarith [min_le_left (c / 4) (ε / 5)]
  obtain ⟨δ₀, hδ₀_pos, hcoord⟩ := hcc ε₀ hε₀_pos
  obtain ⟨N₀, hN₀⟩ := hfc.exists_uniform_plaque_contraction h2ε₀_le
    (lt_min (half_pos hδ₀_pos) hε₀_pos)
  let k : ℕ := N₀ + 1
  have hk_pos : 0 < k := Nat.succ_pos N₀
  let g : M ≃ₜ M := f ^ k
  have htelescope : ∀ {u z' p : M}, p ∈ localUnstableSet f ε₀ z' →
      z' ∈ localUnstableSet f ε₀ (g u) → g.symm p ∈ localUnstableSet f ε₀ u := by
    intro u z' p hp hz' n
    have hp2 : p ∈ localUnstableSet f (2 * ε₀) (g u) := fun j ↦ by
      linarith [dist_triangle ((f ^ (-(j : ℤ))) (g u)) ((f ^ (-(j : ℤ))) z') ((f ^ (-(j : ℤ))) p),
        hz' j, hp j]
    have hcontr := ((hN₀ (n + k) (by omega) (g u)).2 p hp2).le.trans (min_le_right (δ₀ / 2) ε₀)
    have hgu : (f ^ (-((n + k : ℕ) : ℤ))) (g u) = (f ^ (-(n : ℤ))) u := by
      rw [show g u = (f ^ (k : ℤ)) u from (zpow_natCast f k).symm ▸ rfl,
        ← homeomorph_zpow_add_apply, show -((n + k : ℕ) : ℤ) + (k : ℤ) = -(n : ℤ) by omega]
    have hgp : (f ^ (-((n + k : ℕ) : ℤ))) p = (f ^ (-(n : ℤ))) (g.symm p) := by
      have hsymm : g.symm p = (f ^ (-(k : ℤ))) p := by
        rw [← zpow_one g.symm, homeomorph_symm_zpow_apply]
        dsimp only [g]
        rw [← zpow_natCast, ← zpow_mul, mul_neg_one]
      rw [hsymm, ← homeomorph_zpow_add_apply,
        show -((n + k : ℕ) : ℤ) = -(n : ℤ) + -(k : ℤ) by omega]
    rwa [hgu, hgp, dist_comm] at hcontr
  obtain ⟨δ, hδ_pos, hstep⟩ :=
    exists_pos_pseudoOrbit_iterate_lt f k (lt_min (half_pos hδ₀_pos) hε₀_pos)
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  let ζ : ℤ → M := fun q ↦ ξ ((k : ℤ) * q)
  have hζ : ∀ q : ℤ, dist (g (ζ q)) (ζ (q + 1)) < δ₀ / 2 := fun q ↦ by
    dsimp only [g, ζ]
    rw [homeomorph_pow_eq_iterate, show (k : ℤ) * (q + 1) = (k : ℤ) * q + (k : ℤ) by ring]
    exact (hstep ξ hξ ((k : ℤ) * q) k le_rfl).trans_le (min_le_left (δ₀ / 2) ε₀)
  have hex_seg : ∀ T : ℕ, 1 ≤ T → ∃ pT : M,
      ∀ n : ℤ, -((k * T : ℕ) : ℤ) ≤ n → n < ((k * T : ℕ) : ℤ) →
        dist ((f ^ n) pT) (ξ n) ≤ 4 * ε₀ := by
    intro T hT
    classical
    let stepChoice (j : ℕ) (x : M) : M :=
      if h : (localStableSet f ε₀ (ζ (-(T : ℤ) + ((j + 1 : ℕ) : ℤ))) ∩
          localUnstableSet f ε₀ (g x)).Nonempty then h.choose else x
    let w : ℕ → M := fun j ↦ Nat.rec (ζ (-(T : ℤ))) stepChoice j
    have hw_step : ∀ j : ℕ, w j ∈ localStableSet f ε₀ (ζ (-(T : ℤ) + (j : ℤ))) ∧
        (0 < j → w j ∈ localUnstableSet f ε₀ (g (w (j - 1)))) := by
      intro j; induction j with
      | zero =>
        refine ⟨?_, fun h ↦ absurd h (lt_irrefl 0)⟩
        change ζ (-(T : ℤ)) ∈ localStableSet f ε₀ (ζ (-(T : ℤ) + (0 : ℕ)))
        simpa only [Nat.cast_zero, add_zero] using mem_localStableSet_self hε₀_pos.le _
      | succ j ih =>
        set q : ℤ := -(T : ℤ) + (j : ℤ)
        have hgw_lt : dist (g (w j)) (g (ζ q)) < δ₀ / 2 := by
          have hc := ((hN₀ k (Nat.le_succ N₀) (ζ q)).1 (w j)
            (localStableSet_mono (by linarith) _ ih.1)).trans_le (min_le_left (δ₀ / 2) ε₀)
          rwa [show g (w j) = (f ^ (k : ℤ)) (w j) from (zpow_natCast f k).symm ▸ rfl,
            show g (ζ q) = (f ^ (k : ℤ)) (ζ q) from (zpow_natCast f k).symm ▸ rfl]
        have hd : dist (ζ (-(T : ℤ) + ((j + 1 : ℕ) : ℤ))) (g (w j)) < δ₀ := by
          rw [show -(T : ℤ) + ((j + 1 : ℕ) : ℤ) = q + 1 by omega]
          linarith [dist_triangle (ζ (q + 1)) (g (ζ q)) (g (w j)),
            dist_comm (ζ (q + 1)) (g (ζ q)), dist_comm (g (ζ q)) (g (w j)), hζ q]
        have hne := hcoord _ _ hd
        have hw_eq : w (j + 1) = hne.choose := dite_eq_left hne
        exact ⟨hw_eq ▸ hne.choose_spec.1, fun _ ↦ by simpa only [Nat.add_sub_cancel, hw_eq]
          using hne.choose_spec.2⟩
    have hback : ∀ d : ℕ, d ≤ 2 * T →
        (g.symm ^ d) (w (2 * T)) ∈ localUnstableSet f ε₀ (w (2 * T - d)) := by
      intro d hd; induction d with
      | zero =>
        simpa only [pow_zero, Homeomorph.one_apply, Nat.sub_zero] using
          mem_localUnstableSet_self hε₀_pos.le (w (2 * T))
      | succ d ih =>
        have hd_lt : d < 2 * T := Nat.lt_of_succ_le hd
        have hu := (hw_step (2 * T - d)).2 (Nat.sub_pos_of_lt hd_lt)
        rw [show 2 * T - d - 1 = 2 * T - (d + 1) by omega] at hu
        rw [pow_succ', Homeomorph.mul_apply]; exact htelescope (ih hd_lt.le) hu
    refine ⟨(g.symm ^ T) (w (2 * T)), fun n hn_lo hn_hi ↦ ?_⟩
    set r : ℕ := (n % (k : ℤ)).toNat
    set m : ℤ := n / (k : ℤ)
    have hk_zpos : (0 : ℤ) < k := Nat.cast_pos.mpr hk_pos
    have hr_cast : (r : ℤ) = n % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hk_zpos.ne')
    have hr_lt : r < k := Int.ofNat_lt.mp (hr_cast.symm ▸ Int.emod_lt_of_pos n hk_zpos)
    have hn_eq : n = (r : ℤ) + (k : ℤ) * m := by rw [hr_cast, Int.emod_add_mul_ediv]
    have hm_bounds : -(T : ℤ) ≤ m ∧ m < (T : ℤ) := by
      have hr_int : 0 ≤ (r : ℤ) ∧ (r : ℤ) < k := ⟨Nat.cast_nonneg r, Nat.cast_lt.mpr hr_lt⟩
      have hlo : -((k : ℤ) * (T : ℤ)) ≤ (r : ℤ) + (k : ℤ) * m := by
        simpa only [Nat.cast_mul] using hn_eq ▸ hn_lo
      have hhi : (r : ℤ) + (k : ℤ) * m < (k : ℤ) * (T : ℤ) := by
        simpa only [Nat.cast_mul] using hn_eq ▸ hn_hi
      exact ⟨by nlinarith, by nlinarith⟩
    set j : ℕ := (m + (T : ℤ)).toNat
    have hj_lt : j < 2 * T := by omega
    have hm_eq : m = -(T : ℤ) + (j : ℤ) := by omega
    set pT : M := (g.symm ^ T) (w (2 * T))
    have hgm1 : (g ^ (m + 1)) pT ∈ localUnstableSet f ε₀ (w (j + 1)) := by
      have hb := hback (2 * T - (j + 1)) (Nat.sub_le _ _)
      rw [show 2 * T - (2 * T - (j + 1)) = j + 1 by omega] at hb
      have hpow_eq : (g ^ (m + 1)) pT = (g.symm ^ (2 * T - (j + 1))) (w (2 * T)) := by
        dsimp only [pT]
        rw [← zpow_natCast g.symm T, ← zpow_natCast g.symm (2 * T - (j + 1)),
          homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply, ← homeomorph_zpow_add_apply]
        exact congrArg (fun q : ℤ ↦ (g ^ q) (w (2 * T))) (by omega)
      rwa [hpow_eq]
    set s : ℕ := k - r
    have hn_split : n = (k : ℤ) * (m + 1) + -(s : ℤ) := by
      have hs_cast : (s : ℤ) = (k : ℤ) - (r : ℤ) := Int.ofNat_sub hr_lt.le
      linear_combination hn_eq + hs_cast
    have hfpT : (f ^ n) pT = (f ^ (-(s : ℤ))) ((g ^ (m + 1)) pT) := by
      rw [hn_split, add_comm, homeomorph_zpow_add_apply, zpow_mul, zpow_natCast]
    have hfwm : (f ^ (-(s : ℤ))) (g (w j)) = (f ^ (r : ℤ)) (w j) := by
      rw [show g (w j) = (f ^ (k : ℤ)) (w j) from (zpow_natCast f k).symm ▸ rfl,
        ← homeomorph_zpow_add_apply, show -(s : ℤ) + (k : ℤ) = (r : ℤ) by omega]
    have hd1 : dist ((f ^ n) pT) ((f ^ (-(s : ℤ))) (w (j + 1))) ≤ ε₀ :=
      hfpT ▸ dist_comm ((f ^ (-(s : ℤ))) (w (j + 1))) _ ▸ hgm1 s
    have hd2 : dist ((f ^ (-(s : ℤ))) (w (j + 1))) ((f ^ (r : ℤ)) (w j)) ≤ ε₀ :=
      hfwm ▸ dist_comm ((f ^ (-(s : ℤ))) (g (w j))) _ ▸ ((hw_step (j + 1)).2 (Nat.succ_pos j)) s
    have hd3 : dist ((f ^ (r : ℤ)) (w j)) ((f ^ (r : ℤ)) (ζ m)) ≤ ε₀ :=
      hm_eq ▸ dist_comm ((f ^ (r : ℤ)) (ζ (-(T : ℤ) + (j : ℤ)))) _ ▸ (hw_step j).1 r
    have hd4 : dist ((f ^ (r : ℤ)) (ζ m)) (ξ n) ≤ ε₀ := by
      rw [homeomorph_zpow_natCast_eq_iterate, show n = (k : ℤ) * m + (r : ℤ) by omega]
      exact ((hstep ξ hξ ((k : ℤ) * m) r hr_lt.le).trans_le (min_le_right (δ₀ / 2) ε₀)).le
    linarith [dist_triangle4 ((f ^ n) pT) ((f ^ (-(s : ℤ))) (w (j + 1)))
      ((f ^ (r : ℤ)) (w j)) (ξ n),
      dist_triangle ((f ^ (r : ℤ)) (w j)) ((f ^ (r : ℤ)) (ζ m)) (ξ n)]
  choose pSeq hpSeq using fun T : ℕ ↦ hex_seg (T + 1) (Nat.succ_pos T)
  obtain ⟨z, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := pSeq) (fun _ ↦ Set.mem_univ _)
  refine ⟨z, hε, fun n ↦ ?_⟩
  have hcont : Continuous fun x : M ↦ dist ((f ^ n) x) (ξ n) :=
    (f ^ n).continuous.dist continuous_const
  have hle4 : dist ((f ^ n) z) (ξ n) ≤ 4 * ε₀ := by
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_tend) ?_
    filter_upwards [Filter.eventually_ge_atTop n.natAbs] with i hi
    have hφ_ge : n.natAbs < φ i + 1 := Nat.lt_succ_of_le (hi.trans (hφ_mono.id_le i))
    have hT_int : (n.natAbs : ℤ) < ((k * (φ i + 1) : ℕ) : ℤ) :=
      Nat.cast_lt.mpr (lt_of_lt_of_le hφ_ge (Nat.le_mul_of_pos_left _ hk_pos))
    have habs : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
    exact hpSeq (φ i) n (by linarith [neg_abs_le n]) (by linarith [le_abs_self n])
  linarith [min_le_right (c / 4) (ε / 5)]

end CompactShadowingAndBowenWalters

/-! ### Topological Anosov homeomorphisms -/

section TopologicalAnosov

section Metric

variable {M : Type*} [MetricSpace M]

/-- On a metric space, a homeomorphism $f : M \simeq_t M$ is a topological Anosov homeomorphism if
it is two-sided expansive and has the two-sided shadowing property. -/
def IsTopologicalAnosov (f : M ≃ₜ M) : Prop := IsTwoSidedExpansive f ∧ HasTwoSidedShadowing f

/-- Definitional unfolding of `Dynamics.IsTopologicalAnosov`. -/
lemma isTopologicalAnosov_def (f : M ≃ₜ M) :
    IsTopologicalAnosov f = (IsTwoSidedExpansive f ∧ HasTwoSidedShadowing f) := rfl

/-- Characterization of `Dynamics.IsTopologicalAnosov` as two-sided expansivity together with
two-sided shadowing. -/
@[simp, grind =] lemma isTopologicalAnosov_iff {f : M ≃ₜ M} :
    IsTopologicalAnosov f ↔ IsTwoSidedExpansive f ∧ HasTwoSidedShadowing f := Iff.rfl

/-- Every topological Anosov homeomorphism is two-sided expansive. -/
theorem IsTopologicalAnosov.isTwoSidedExpansive {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) :
    IsTwoSidedExpansive f := hf.1

/-- Every topological Anosov homeomorphism has the two-sided shadowing property. -/
theorem IsTopologicalAnosov.hasTwoSidedShadowing {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) :
    HasTwoSidedShadowing f := hf.2

/-- The inverse of a topological Anosov homeomorphism is topological Anosov. -/
theorem IsTopologicalAnosov.symm {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) :
    IsTopologicalAnosov f.symm := ⟨isTwoSidedExpansive_symm_iff.mpr hf.1, hf.2.symm⟩

/-- Inversion symmetry of `Dynamics.IsTopologicalAnosov`. -/
theorem isTopologicalAnosov_symm_iff {f : M ≃ₜ M} :
    IsTopologicalAnosov f.symm ↔ IsTopologicalAnosov f :=
  ⟨fun h ↦ h.symm, IsTopologicalAnosov.symm⟩

end Metric

section CompactMetric
variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- On a compact metric space, a homeomorphism is topological Anosov iff it is two-sided expansive
and has canonical coordinates. -/
theorem isTopologicalAnosov_iff_hasCanonicalCoordinates {f : M ≃ₜ M} :
    IsTopologicalAnosov f ↔ IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f :=
  and_congr_right fun hf ↦ hf.hasTwoSidedShadowing_iff_hasCanonicalCoordinates

/-- Equivalent characterizations of `Dynamics.IsTopologicalAnosov` on a compact metric space. -/
theorem isTopologicalAnosov_tfae (f : M ≃ₜ M) :
    [IsTopologicalAnosov f, IsTwoSidedExpansive f ∧ HasTwoSidedShadowing f,
      IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f].TFAE := by
  tfae_have 1 ↔ 2 := Iff.rfl
  tfae_have 1 ↔ 3 := isTopologicalAnosov_iff_hasCanonicalCoordinates
  tfae_finish

/-- On a compact metric space, $f^k$ ($k > 0$) is topological Anosov iff $f$ is. -/
theorem isTopologicalAnosov_pow_iff_of_compactSpace {f : M ≃ₜ M} {k : ℕ} (hk : 0 < k) :
    IsTopologicalAnosov (f ^ k) ↔ IsTopologicalAnosov f :=
  and_congr (isTwoSidedExpansive_pow_iff_of_compactSpace hk)
    (hasTwoSidedShadowing_pow_iff_of_compactSpace hk)

end CompactMetric

/-- On compact metric spaces, the topological Anosov property is invariant under topological
conjugacy. -/
theorem isTopologicalAnosov_iff_of_homeomorph_compactSpace {M N : Type*}
    [MetricSpace M] [CompactSpace M] [MetricSpace N] [CompactSpace N]
    {e : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N} (hconj : Function.Semiconj e f g) :
    IsTopologicalAnosov f ↔ IsTopologicalAnosov g :=
  and_congr (isTwoSidedExpansive_iff_of_homeomorph_compactSpace hconj)
    (hasTwoSidedShadowing_iff_of_homeomorph_compactSpace hconj)

end TopologicalAnosov

/-! ### Symbolic shift realizations and nontrivial positive and negative witnesses -/

section ShiftAndWitnesses

section TwoSidedShiftShadowing

variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] twoSidedShiftMetricSpace

private lemma dist_twoSidedShift_le_pow {x y : ℤ → A} {N : ℕ}
    (heq : ∀ m : ℕ, m < N → x (intNatEquiv.symm m) = y (intNatEquiv.symm m)) :
    dist x y ≤ (1 / 2 : ℝ) ^ N := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  change dist (φ x) (φ y) ≤ (1 / 2 : ℝ) ^ N
  exact PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr heq)

private lemma apply_eq_of_dist_twoSidedShift_lt {x y : ℤ → A} {M : ℕ}
    (hlt : dist x y < (1 / 2 : ℝ) ^ M) {j : ℤ} (hj : intNatEquiv j ≤ M) : x j = y j := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  have hlt' : dist (φ x) (φ y) < (1 / 2 : ℝ) ^ M := hlt
  simpa only [φ, Equiv.symm_apply_apply] using PiNat.apply_eq_of_dist_lt hlt' hj

/-- Over any discrete alphabet `A`, the bilateral full shift `Dynamics.twoSidedShift A` equipped
with `Dynamics.twoSidedShiftMetricSpace A` has the two-sided shadowing property. -/
theorem hasTwoSidedShadowing_twoSidedShift : HasTwoSidedShadowing (twoSidedShift A) := by
  intro ε hε
  obtain ⟨N, hN_lt⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let K : ℕ := (Finset.range N).sup fun m ↦ (intNatEquiv.symm m).natAbs
  let M : ℕ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).sup intNatEquiv + 1
  refine ⟨(1 / 2 : ℝ) ^ M, by positivity, fun ξ hξ ↦ ?_⟩
  have hstep_coord : ∀ (n j : ℤ), |j| ≤ (K : ℤ) → ξ n (j + 1) = ξ (n + 1) j := fun n j hj ↦
    apply_eq_of_dist_twoSidedShift_lt A (hξ.2 n)
      ((Finset.le_sup (f := intNatEquiv) (Finset.mem_Icc.mpr (abs_le.mp hj))).trans (Nat.le_succ _))
  let z : ℤ → A := fun n ↦ ξ n 0
  have hz_step : ∀ d : ℕ, d ≤ K → ∀ n : ℤ,
      ξ n (d : ℤ) = z (n + (d : ℤ)) ∧ ξ n (-(d : ℤ)) = z (n - (d : ℤ)) := by
    intro d hd; induction d with
    | zero => intro n; simp [z]
    | succ d ih =>
      intro n; have hd_lt : d < K := Nat.lt_of_succ_le hd
      have habs1 : |(d : ℤ)| ≤ (K : ℤ) := by rw [abs_of_nonneg (Nat.cast_nonneg d)]; omega
      have habs2 : |-((d + 1 : ℕ) : ℤ)| ≤ (K : ℤ) := by
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; omega
      have hback := hstep_coord (n - 1) (-((d + 1 : ℕ) : ℤ)) habs2
      rw [show -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) by omega, show n - 1 + 1 = n by omega] at hback
      refine ⟨?_, ?_⟩
      · rw [show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; rfl,
          hstep_coord n (d : ℤ) habs1, (ih hd_lt.le (n + 1)).1]; exact congrArg z (by omega)
      · rw [← hback, (ih hd_lt.le (n - 1)).2]; exact congrArg z (by omega)
  refine ⟨z, hε, fun n ↦ lt_of_le_of_lt (dist_twoSidedShift_le_pow A fun m hm ↦ ?_) hN_lt⟩
  set j : ℤ := intNatEquiv.symm m
  have hj_le : j.natAbs ≤ K :=
    Finset.le_sup (f := fun m ↦ (intNatEquiv.symm m).natAbs) (Finset.mem_range.mpr hm)
  rw [twoSidedShift_zpow_apply]
  rcases Int.natAbs_eq j with hj_pos | hj_neg
  · rw [hj_pos, (hz_step j.natAbs hj_le n).1, add_comm]
  · rw [hj_neg, (hz_step j.natAbs hj_le n).2]; exact congrArg z (by omega)

/-- Over any discrete alphabet `A`, the bilateral full shift `Dynamics.twoSidedShift A` equipped
with `Dynamics.twoSidedShiftMetricSpace A` is a topological Anosov homeomorphism. -/
theorem isTopologicalAnosov_twoSidedShift : IsTopologicalAnosov (twoSidedShift A) :=
  ⟨isTwoSidedExpansive_twoSidedShift A, hasTwoSidedShadowing_twoSidedShift A⟩

end TwoSidedShiftShadowing

/-- On a nontrivial connected metric space, `Homeomorph.refl M` is not two-sided expansive. -/
theorem not_isTwoSidedExpansive_refl {M : Type*} [MetricSpace M] [ConnectedSpace M]
    [Nontrivial M] : ¬ IsTwoSidedExpansive (Homeomorph.refl M) := by
  rintro ⟨c, hc_pos, hexp⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hex_near : ∃ w : M, w ≠ x ∧ dist w x ≤ c := by
    by_contra! hall
    have hball_eq : Metric.ball x c = {x} := by
      ext w; simp only [Metric.mem_ball, Set.mem_singleton_iff]
      exact ⟨fun hw ↦ by by_contra hne; linarith [hall w hne],
        fun hwx ↦ by simpa only [hwx, dist_self] using hc_pos⟩
    rcases isClopen_iff.mp ⟨isClosed_singleton, hball_eq ▸ Metric.isOpen_ball⟩ with hempty | huniv
    · exact (Set.singleton_nonempty x).ne_empty hempty
    · exact hxy (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)).symm
  obtain ⟨w, hwx, hdist⟩ := hex_near
  refine hwx (hexp fun n ↦ ?_)
  change dist (((1 : M ≃ₜ M) ^ n) w) (((1 : M ≃ₜ M) ^ n) x) ≤ c
  simpa only [one_zpow, Homeomorph.one_apply] using hdist

/-- On a nontrivial connected metric space, `Homeomorph.refl M` is not topological Anosov. -/
theorem not_isTopologicalAnosov_refl {M : Type*} [MetricSpace M] [ConnectedSpace M]
    [Nontrivial M] : ¬ IsTopologicalAnosov (Homeomorph.refl M) :=
  fun hf ↦ not_isTwoSidedExpansive_refl hf.isTwoSidedExpansive

/-- Non-vacuity witness: there exists a nontrivial compact metric space carrying a topological
Anosov homeomorphism (realized by the bilateral full shift over `Bool`). -/
theorem exists_nontrivial_isTopologicalAnosov :
    ∃ (M : Type) (_ : MetricSpace M), CompactSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, IsTopologicalAnosov f :=
  ⟨ℤ → Bool, twoSidedShiftMetricSpace Bool, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    twoSidedShift Bool, @isTopologicalAnosov_twoSidedShift Bool _ _⟩

/-- Non-tautology witness: there exists a nontrivial connected metric space carrying a
homeomorphism that is not topological Anosov (`Homeomorph.refl ℝ`). -/
theorem exists_nontrivial_not_isTopologicalAnosov :
    ∃ (M : Type) (_ : MetricSpace M), ConnectedSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, ¬ IsTopologicalAnosov f :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Homeomorph.refl ℝ,
    not_isTopologicalAnosov_refl⟩

end ShiftAndWitnesses

end Dynamics
