module

public import PaperLib.Topology.Algebra.Group.StrubleMetric
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# The Malicki–Solecki Theorem for Locally Compact Polish Groups

Every locally compact Polish topological group `G` is topologically isomorphic (as a bundled
`ContinuousMulEquiv`) to the full isometry group `X ≃ᵢ X` of a locally compact Polish metric space
`X`, equipped with the compact-open (equivalently, pointwise-convergence) topology of
`TauCeti.Topology.MetricSpace.Isometry.Group`.

Starting from Struble's compatible proper group pseudo-norm
`p := TopologicalGroup.compatibleProperGroupPseudoNorm G`
(`PaperLib.Topology.Algebra.Group.StrubleMetric`), the truncated left-invariant metric
`dbar x y := min (p (x⁻¹ * y)) 1` is bounded by `1` and compatible with the topology of `G`.
Choosing a sequence `s : ℕ → G` such that `{1} ∪ Set.range s` is dense in `G` and `s n ≠ 1`
whenever `Nontrivial G`, we build the concrete metric space `MalickiSoleckiSpace G` on
`G × (Unit ⊕ (ℕ × Bool))` with sheet weights `10 ^ (2 * (n + 1))` and `10 ^ (2 * (n + 1) + 1)`
and inter-layer links `L n = 10 ^ (2 * (n + 1) + 1) - (1 / 2) * 10 ^ (2 * (n + 1))`. Exact-distance
signatures force every isometry of `MalickiSoleckiSpace G` to preserve every sheet, synchronize
coordinates across sheets, preserve `{ψ₀ g, ψ₀ (g * s n)} = {ψ₀ g, ψ₀ g * s n}`, and hence
act by left multiplication `leftMulIsometry g` for a unique `g : G`.

## Main declarations

- `TopologicalGroup.MalickiSoleckiSpace`: concrete carrier `G × (Unit ⊕ (ℕ × Bool))` with
  `toProdEquiv`, `instTopologicalSpace`, `homeomorphProd`, `instLocallyCompactSpace`, and
  `instPolishSpace`.
- `TopologicalGroup.MalickiSoleckiSpace.truncatedLeftDist`,
  `TopologicalGroup.MalickiSoleckiSpace.rigidifyingSeq`,
  `TopologicalGroup.MalickiSoleckiSpace.sheetWeight`,
  `TopologicalGroup.MalickiSoleckiSpace.linkWeight`,
  `TopologicalGroup.MalickiSoleckiSpace.msDist`,
  `TopologicalGroup.MalickiSoleckiSpace.instMetricSpace`,
  `TopologicalGroup.MalickiSoleckiSpace.dist_def`: bounded left-invariant Struble metric, dense
  rigidifying sequence, sheet/link weights, distance function, and compatible metric structure.
- `TopologicalGroup.MalickiSoleckiSpace.leftMulIsometry`,
  `TopologicalGroup.MalickiSoleckiSpace.eq_leftMulIsometry_of_isometryEquiv`: left-translation
  isometries and rigidity of the full isometry group.
- `TopologicalGroup.malickiSoleckiEquiv`,
  `TopologicalGroup.exists_locallyCompact_polish_metricSpace_isometryEquiv`: the Malicki–Solecki
  topological group isomorphism `G ≃ₜ* (X ≃ᵢ X)` on `X = MalickiSoleckiSpace G` and its
  existential form.
- Concrete witnesses on `Multiplicative ℝ`, `Circle`, and Euclidean `ℝ` (sharpness of
  rigidification).

## References

* Timur Oikhberg, Mary Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces*, arXiv:2405.11148
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set Topology

universe u

namespace TopologicalGroup

/-- The Malicki–Solecki rigidified space associated to a group `G`, carried by
`G × (Unit ⊕ (ℕ × Bool))` where `Sum.inl ()` indexes the base sheet `G` and `Sum.inr (n, b)`
indexes the countable family of paired rigidifying twin sheets. -/
@[ext]
structure MalickiSoleckiSpace (G : Type u) : Type u where
  /-- The group coordinate of a point in `MalickiSoleckiSpace G`. -/
  fst : G
  /-- The sheet index in `Unit ⊕ (ℕ × Bool)`. -/
  snd : Unit ⊕ (ℕ × Bool)

namespace MalickiSoleckiSpace

section CarrierTopology

/-- Equivalence between `MalickiSoleckiSpace G` and `G × (Unit ⊕ (ℕ × Bool))`. -/
@[expose]
def toProdEquiv (G : Type*) : MalickiSoleckiSpace G ≃ G × (Unit ⊕ (ℕ × Bool)) where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma toProdEquiv_def (G : Type*) (p : MalickiSoleckiSpace G) :
    toProdEquiv G p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem toProdEquiv_apply (G : Type*) (x : G) (α : Unit ⊕ (ℕ × Bool)) :
    toProdEquiv G ⟨x, α⟩ = (x, α) := rfl

@[simp, grind =]
theorem toProdEquiv_symm_apply (G : Type*) (p : G × (Unit ⊕ (ℕ × Bool))) :
    (toProdEquiv G).symm p = ⟨p.1, p.2⟩ := rfl

@[simp]
theorem mk_fst {G : Type*} (x : G) (α : Unit ⊕ (ℕ × Bool)) :
    (⟨x, α⟩ : MalickiSoleckiSpace G).fst = x := rfl

@[simp]
theorem mk_snd {G : Type*} (x : G) (α : Unit ⊕ (ℕ × Bool)) :
    (⟨x, α⟩ : MalickiSoleckiSpace G).snd = α := rfl

/-- The product topology of `G` and discrete `Unit ⊕ (ℕ × Bool)` pulled back to
`MalickiSoleckiSpace G`. -/
instance instTopologicalSpace (G : Type*) [TopologicalSpace G] :
    TopologicalSpace (MalickiSoleckiSpace G) :=
  TopologicalSpace.induced (toProdEquiv G) inferInstance

/-- Canonical homeomorphism between `MalickiSoleckiSpace G` and the product space
`G × (Unit ⊕ (ℕ × Bool))` where `Unit ⊕ (ℕ × Bool)` carries the discrete topology. -/
@[expose]
def homeomorphProd (G : Type*) [TopologicalSpace G] :
    MalickiSoleckiSpace G ≃ₜ G × (Unit ⊕ (ℕ × Bool)) :=
  (toProdEquiv G).toHomeomorphOfIsInducing ⟨rfl⟩

@[simp, grind =]
theorem homeomorphProd_apply {G : Type*} [TopologicalSpace G] (p : MalickiSoleckiSpace G) :
    homeomorphProd G p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem homeomorphProd_symm_apply {G : Type*} [TopologicalSpace G]
    (p : G × (Unit ⊕ (ℕ × Bool))) :
    (homeomorphProd G).symm p = ⟨p.1, p.2⟩ := rfl

/-- Continuity of the group-coordinate projection `MalickiSoleckiSpace.fst`. -/
theorem continuous_fst {G : Type*} [TopologicalSpace G] :
    Continuous (fst : MalickiSoleckiSpace G → G) :=
  _root_.continuous_fst.comp (homeomorphProd G).continuous

/-- Continuity of embedding `G` onto a fixed sheet `α`. -/
theorem continuous_mk_sheet {G : Type*} [TopologicalSpace G] (α : Unit ⊕ (ℕ × Bool)) :
    Continuous (fun x : G ↦ (⟨x, α⟩ : MalickiSoleckiSpace G)) :=
  (homeomorphProd G).symm.continuous.comp (continuous_id.prodMk continuous_const)

/-- `MalickiSoleckiSpace G` is locally compact whenever `G` is locally compact. -/
instance instLocallyCompactSpace (G : Type*) [TopologicalSpace G] [LocallyCompactSpace G] :
    LocallyCompactSpace (MalickiSoleckiSpace G) := by
  have hlc : LocallyCompactSpace (Unit ⊕ (ℕ × Bool)) :=
    ⟨fun x n hx ↦
      ⟨{x}, (isOpen_discrete _).mem_nhds rfl, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hx),
        isCompact_singleton⟩⟩
  exact (homeomorphProd G).isClosedEmbedding.locallyCompactSpace

/-- `MalickiSoleckiSpace G` is a Polish space whenever `G` is a Polish space. -/
instance instPolishSpace (G : Type*) [TopologicalSpace G] [PolishSpace G] :
    PolishSpace (MalickiSoleckiSpace G) :=
  (homeomorphProd G).isClosedEmbedding.polishSpace

end CarrierTopology

section WeightsAndStruble

/-- Sheet weight `c : Unit ⊕ (ℕ × Bool) → ℝ` assigning `0` to `inl ()`, `10 ^ (2 * (n + 1))`
to `inr (n, false)`, and `10 ^ (2 * (n + 1) + 1)` to `inr (n, true)`. -/
@[expose]
def sheetWeight : Unit ⊕ (ℕ × Bool) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (n, false) => (10 : ℝ) ^ (2 * (n + 1))
  | Sum.inr (n, true) => (10 : ℝ) ^ (2 * (n + 1) + 1)

@[simp, grind =] theorem sheetWeight_inl (u : Unit) : sheetWeight (Sum.inl u) = 0 := rfl

@[simp, grind =]
theorem sheetWeight_inr_false (n : ℕ) :
    sheetWeight (Sum.inr (n, false)) = (10 : ℝ) ^ (2 * (n + 1)) := rfl

@[simp, grind =]
theorem sheetWeight_inr_true (n : ℕ) :
    sheetWeight (Sum.inr (n, true)) = (10 : ℝ) ^ (2 * (n + 1) + 1) := rfl

/-- Inter-layer link weight `L n = 10 ^ (2 * (n + 1) + 1) - (1 / 2) * 10 ^ (2 * (n + 1))`
separating the twin sheets `inr (n, false)` and `inr (n, true)`. -/
@[expose]
def linkWeight (n : ℕ) : ℝ :=
  (10 : ℝ) ^ (2 * (n + 1) + 1) - (1 / 2 : ℝ) * (10 : ℝ) ^ (2 * (n + 1))

lemma linkWeight_def (n : ℕ) :
    linkWeight n = (10 : ℝ) ^ (2 * (n + 1) + 1) - (1 / 2 : ℝ) * (10 : ℝ) ^ (2 * (n + 1)) := rfl

private lemma pow_ten_pos (k : ℕ) : (0 : ℝ) < (10 : ℝ) ^ k := by positivity

private lemma pow_ten_add_pow_ten_ne_of_le {a b k : ℕ} (hab : a ≤ b) :
    (10 : ℝ) ^ a + (10 : ℝ) ^ b ≠ (10 : ℝ) ^ k := by
  have h1 : (10 : ℝ) ^ a ≤ (10 : ℝ) ^ b := by gcongr; norm_num
  rcases le_or_gt k b with hkb | hbk
  · have h2 : (10 : ℝ) ^ k ≤ (10 : ℝ) ^ b := by gcongr; norm_num
    linarith [pow_ten_pos a]
  · have h2 : (10 : ℝ) ^ (b + 1) ≤ (10 : ℝ) ^ k := by
      gcongr
      · norm_num
      · exact hbk
    rw [pow_succ] at h2
    linarith [pow_ten_pos b]

private lemma pow_ten_add_pow_ten_ne (a b k : ℕ) :
    (10 : ℝ) ^ a + (10 : ℝ) ^ b ≠ (10 : ℝ) ^ k := by
  rcases le_total a b with hab | hba
  · exact pow_ten_add_pow_ten_ne_of_le hab
  · rw [add_comm]; exact pow_ten_add_pow_ten_ne_of_le hba

private lemma pow_ten_add_small_eq_iff {m k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 10) :
    (10 : ℝ) ^ m + r = (10 : ℝ) ^ k ↔ m = k ∧ r = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  rcases lt_trichotomy m k with hmk | rfl | hkm
  · have hk : (10 : ℝ) ^ (m + 1) ≤ (10 : ℝ) ^ k := by
      gcongr
      · norm_num
      · exact hmk
    have hm1 : (1 : ℝ) ≤ (10 : ℝ) ^ m := by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)
    rw [pow_succ] at hk; linarith
  · exact ⟨rfl, by linarith⟩
  · have hm : (10 : ℝ) ^ (k + 1) ≤ (10 : ℝ) ^ m := by
      gcongr
      · norm_num
      · exact hkm
    rw [pow_succ] at hm; linarith [pow_ten_pos k]

private lemma linkWeight_eq (n : ℕ) :
    linkWeight n = (19 / 2 : ℝ) * (10 : ℝ) ^ (2 * (n + 1)) := by
  rw [linkWeight_def, pow_succ]; ring

private lemma linkWeight_add_small_ne_pow_ten (n k : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1 / 10) : linkWeight n + r ≠ (10 : ℝ) ^ k := by
  rw [linkWeight_eq]
  have hm1 : (1 : ℝ) ≤ (10 : ℝ) ^ (2 * (n + 1)) := by
    simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)
  rcases le_or_gt k (2 * (n + 1)) with hk | hk
  · have hle : (10 : ℝ) ^ k ≤ (10 : ℝ) ^ (2 * (n + 1)) := by gcongr; norm_num
    linarith
  · have hge : (10 : ℝ) ^ (2 * (n + 1) + 1) ≤ (10 : ℝ) ^ k := by
      gcongr
      · norm_num
      · exact hk
    rw [pow_succ] at hge; linarith

private lemma hundred_le_pow_two_succ (n : ℕ) : (100 : ℝ) ≤ (10 : ℝ) ^ (2 * (n + 1)) := by
  calc (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
    _ ≤ (10 : ℝ) ^ (2 * (n + 1)) := by
      gcongr
      · norm_num
      · omega

private lemma hundred_le_sheetWeight_inr (p : ℕ × Bool) : 100 ≤ sheetWeight (Sum.inr p) := by
  rcases p with ⟨n, b⟩
  cases b
  · rw [sheetWeight_inr_false]; exact hundred_le_pow_two_succ n
  · rw [sheetWeight_inr_true, pow_succ]; linarith [hundred_le_pow_two_succ n]

private lemma sheetWeight_inr_exp (p : ℕ × Bool) :
    ∃ k : ℕ, 2 ≤ k ∧ sheetWeight (Sum.inr p) = (10 : ℝ) ^ k := by
  rcases p with ⟨n, b⟩
  cases b
  · exact ⟨2 * (n + 1), by omega, rfl⟩
  · exact ⟨2 * (n + 1) + 1, by omega, rfl⟩

/-- Truncated left-invariant compatible metric `min (p (x⁻¹ * y)) 1` on `G`, induced by Struble's
compatible proper group pseudo-norm `TopologicalGroup.compatibleProperGroupPseudoNorm G`. -/
@[expose]
def truncatedLeftDist (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] (x y : G) : ℝ :=
  min (TopologicalGroup.compatibleProperGroupPseudoNorm G (x⁻¹ * y)) 1

lemma truncatedLeftDist_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] (x y : G) :
    truncatedLeftDist G x y =
      min (TopologicalGroup.compatibleProperGroupPseudoNorm G (x⁻¹ * y)) 1 := rfl

section TruncatedDistProps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [PolishSpace G]

private lemma truncatedLeftDist_nonneg (x y : G) : 0 ≤ truncatedLeftDist G x y :=
  le_min ((TopologicalGroup.compatibleProperGroupPseudoNorm G).nonneg _) zero_le_one

private lemma truncatedLeftDist_le_one (x y : G) : truncatedLeftDist G x y ≤ 1 := min_le_right _ _

private lemma truncatedLeftDist_self (x : G) : truncatedLeftDist G x x = 0 := by
  simp [truncatedLeftDist_def, (TopologicalGroup.compatibleProperGroupPseudoNorm G).map_one]

private lemma truncatedLeftDist_comm (x y : G) :
    truncatedLeftDist G x y = truncatedLeftDist G y x := by
  refine congrArg (min · 1) ?_
  simpa [mul_inv_rev, inv_inv] using
    ((TopologicalGroup.compatibleProperGroupPseudoNorm G).map_inv (x⁻¹ * y)).symm

private lemma truncatedLeftDist_eq_zero_iff (x y : G) :
    truncatedLeftDist G x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ truncatedLeftDist_self x⟩
  have hp0 : TopologicalGroup.compatibleProperGroupPseudoNorm G (x⁻¹ * y) = 0 := by
    by_contra hne
    have hpos : 0 < TopologicalGroup.compatibleProperGroupPseudoNorm G (x⁻¹ * y) :=
      lt_of_le_of_ne ((TopologicalGroup.compatibleProperGroupPseudoNorm G).nonneg _)
        (Ne.symm hne)
    exact (ne_of_gt (lt_min hpos zero_lt_one)) h
  exact inv_mul_eq_one.mp ((TopologicalGroup.isNorm_compatibleProperGroupPseudoNorm G) _ hp0)

private lemma truncatedLeftDist_triangle (x y z : G) :
    truncatedLeftDist G x z ≤ truncatedLeftDist G x y + truncatedLeftDist G y z := by
  let p := TopologicalGroup.compatibleProperGroupPseudoNorm G
  by_cases hxy : 1 ≤ p (x⁻¹ * y)
  · have hm : truncatedLeftDist G x y = 1 := min_eq_right hxy
    linarith [truncatedLeftDist_le_one x z, truncatedLeftDist_nonneg y z]
  · by_cases hyz : 1 ≤ p (y⁻¹ * z)
    · have hm : truncatedLeftDist G y z = 1 := min_eq_right hyz
      linarith [truncatedLeftDist_le_one x z, truncatedLeftDist_nonneg x y]
    · push Not at hxy hyz
      have h1 : truncatedLeftDist G x y = p (x⁻¹ * y) := min_eq_left hxy.le
      have h2 : truncatedLeftDist G y z = p (y⁻¹ * z) := min_eq_left hyz.le
      have hmul : p (x⁻¹ * z) ≤ p (x⁻¹ * y) + p (y⁻¹ * z) := by
        simpa [mul_assoc] using p.mul_le (x⁻¹ * y) (y⁻¹ * z)
      exact (min_le_left _ _).trans (hmul.trans_eq (by rw [h1, h2]))

private lemma truncatedLeftDist_mul_left (g x y : G) :
    truncatedLeftDist G (g * x) (g * y) = truncatedLeftDist G x y := by
  simp [truncatedLeftDist_def, mul_inv_rev, mul_assoc]

private lemma continuous_truncatedLeftDist_right (x : G) :
    Continuous (fun y : G ↦ truncatedLeftDist G x y) :=
  ((TopologicalGroup.compatibleProperGroupPseudoNorm G).continuous.comp
    (continuous_const.mul continuous_id)).min continuous_const

private lemma exists_truncatedLeftDist_lt_subset {x : G} {U : Set G} (hU : U ∈ 𝓝 x) :
    ∃ δ > 0, ∀ y : G, truncatedLeftDist G x y < δ → y ∈ U := by
  let p := TopologicalGroup.compatibleProperGroupPseudoNorm G
  have hpre : (x * ·) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_const_mul x).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hrU⟩ :=
    (TopologicalGroup.isCompatible_compatibleProperGroupPseudoNorm G).exists_openBall_subset hpre
  refine ⟨min r 1, lt_min hr zero_lt_one, fun y hy ↦ ?_⟩
  have hlt1 : p (x⁻¹ * y) < 1 := by
    by_contra hge; push Not at hge
    have hm : truncatedLeftDist G x y = 1 := min_eq_right hge
    linarith [min_le_right r 1]
  have hp_lt : p (x⁻¹ * y) < r := by
    have hm : truncatedLeftDist G x y = p (x⁻¹ * y) := min_eq_left hlt1.le
    exact (hm ▸ hy).trans_le (min_le_left r 1)
  simpa using hrU hp_lt

end TruncatedDistProps

/-- Existence of a sequence `s : ℕ → G` in a Polish topological group `G` such that `{1} ∪ range s`
is dense in `G` and `s n ≠ 1` for all `n` whenever `G` is nontrivial. -/
theorem exists_rigidifyingSeq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] :
    ∃ s : ℕ → G, Dense ({(1 : G)} ∪ Set.range s) ∧ (Nontrivial G → ∀ n, s n ≠ 1) := by
  classical
  rcases subsingleton_or_nontrivial G with hss | hnt
  · refine ⟨fun _ ↦ 1, ?_, fun hnt' ↦ absurd hnt' (not_nontrivial G)⟩
    rw [show ({(1 : G)} ∪ Set.range (fun _ : ℕ ↦ (1 : G))) = Set.univ from
      Set.eq_univ_of_forall fun x ↦ Or.inl (Subsingleton.elim x 1)]
    exact dense_univ
  · have hne : ({(1 : G)}ᶜ : Set G).Nonempty := by
      obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
      exact if ha : a = 1 then ⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩ else ⟨a, ha⟩
    by_cases hdisc : DiscreteTopology G
    · have hcntG : Countable G := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
      obtain ⟨s, hs⟩ := (Set.to_countable ({(1 : G)}ᶜ : Set G)).exists_eq_range hne
      refine ⟨s, by rw [← hs, Set.union_compl_self]; exact dense_univ, fun _ n ↦ ?_⟩
      have hmem : s n ∈ Set.range s := Set.mem_range_self n; rwa [← hs] at hmem
    · have hdenseC : Dense ({(1 : G)}ᶜ : Set G) := by
        rw [dense_iff_inter_open]; intro U hUo hUne; by_contra hdisj
        have hU1 : U = {1} := Set.Subset.antisymm
          (fun x hx ↦ by_contra fun hx1 ↦ hdisj ⟨x, hx, hx1⟩)
          (let ⟨y, hy⟩ := hUne
           Set.singleton_subset_iff.mpr ((by_contra fun hy1 ↦ hdisj ⟨y, hy, hy1⟩) ▸ hy))
        apply hdisc
        refine discreteTopology_iff_isOpen_singleton.mpr fun g ↦ ?_
        have himg : (Homeomorph.mulLeft g) '' ({(1 : G)} : Set G) = {g} := by simp
        exact himg ▸ (Homeomorph.mulLeft g).isOpenMap _ (hU1 ▸ hUo)
      have hne_sub : Nonempty ({(1 : G)}ᶜ : Set G) := hne.to_subtype
      obtain ⟨t, ht⟩ := TopologicalSpace.exists_dense_seq ({(1 : G)}ᶜ : Set G)
      have htd : Dense (Set.range t) := ht
      refine ⟨fun n ↦ (t n).val, Dense.mono Set.subset_union_right ?_, fun _ n ↦ (t n).property⟩
      rw [dense_iff_inter_open]; intro U hUo hUne
      obtain ⟨x, hxU, hxC⟩ := hdenseC.inter_open_nonempty U hUo hUne
      obtain ⟨_, hyU, n, htn⟩ :=
        htd.inter_open_nonempty _ (hUo.preimage continuous_subtypeVal) ⟨⟨x, hxC⟩, hxU⟩
      exact ⟨(t n).val, by simpa [htn] using hyU, Set.mem_range_self n⟩

/-- Rigidifying sequence `s : ℕ → G` with `{1} ∪ Set.range s` dense in `G` and `s n ≠ 1`
for every `n : ℕ` whenever `Nontrivial G`. -/
def rigidifyingSeq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] : ℕ → G :=
  (exists_rigidifyingSeq G).choose

/-- `{1} ∪ Set.range (rigidifyingSeq G)` is dense in `G`. -/
theorem dense_singleton_union_range_rigidifyingSeq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] :
    Dense ({(1 : G)} ∪ Set.range (rigidifyingSeq G)) :=
  (exists_rigidifyingSeq G).choose_spec.1

/-- Every term of `rigidifyingSeq G` is distinct from `1` when `G` is nontrivial. -/
theorem rigidifyingSeq_ne_one (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [Nontrivial G] (n : ℕ) : rigidifyingSeq G n ≠ 1 :=
  (exists_rigidifyingSeq G).choose_spec.2 ‹Nontrivial G› n

end WeightsAndStruble

section MetricConstruction

private def hasCrossFiber : Unit ⊕ (ℕ × Bool) → Unit ⊕ (ℕ × Bool) → Bool
  | Sum.inl _, Sum.inl _ => true
  | Sum.inl _, Sum.inr _ => true
  | Sum.inr _, Sum.inl _ => true
  | Sum.inr (n, _), Sum.inr (m, _) => decide (n = m)

private lemma hasCrossFiber_comm (α β : Unit ⊕ (ℕ × Bool)) :
    hasCrossFiber α β = hasCrossFiber β α := by
  rcases α with u₁ | ⟨n, b₁⟩ <;> rcases β with u₂ | ⟨m, b₂⟩ <;> simp [hasCrossFiber, eq_comm]

private def baseDist : Unit ⊕ (ℕ × Bool) → Unit ⊕ (ℕ × Bool) → ℝ
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr (n, false), Sum.inr (m, false) =>
      if n = m then 0 else sheetWeight (Sum.inr (n, false)) + sheetWeight (Sum.inr (m, false))
  | Sum.inr (n, true), Sum.inr (m, true) =>
      if n = m then 0 else sheetWeight (Sum.inr (n, true)) + sheetWeight (Sum.inr (m, true))
  | Sum.inl _, Sum.inr (n, false) => sheetWeight (Sum.inr (n, false))
  | Sum.inr (n, false), Sum.inl _ => sheetWeight (Sum.inr (n, false))
  | Sum.inl _, Sum.inr (n, true) => sheetWeight (Sum.inr (n, true))
  | Sum.inr (n, true), Sum.inl _ => sheetWeight (Sum.inr (n, true))
  | Sum.inr (n, false), Sum.inr (m, true) =>
      if n = m then linkWeight n
      else sheetWeight (Sum.inr (n, false)) + sheetWeight (Sum.inr (m, true))
  | Sum.inr (n, true), Sum.inr (m, false) =>
      if n = m then linkWeight n
      else sheetWeight (Sum.inr (n, true)) + sheetWeight (Sum.inr (m, false))

private def fiberDist {G : Type*} [Mul G] (dbar : G → G → ℝ) (s : ℕ → G)
    (u v : MalickiSoleckiSpace G) : ℝ :=
  match u.snd, v.snd with
  | Sum.inl _, Sum.inl _ => (1 / 10 : ℝ) * dbar u.fst v.fst
  | Sum.inr (n, false), Sum.inr (m, false) =>
      if n = m then (1 / 10 : ℝ) * dbar u.fst v.fst else 0
  | Sum.inr (n, true), Sum.inr (m, true) =>
      if n = m then
        (1 / 10 : ℝ) * dbar u.fst v.fst + (1 / 10 : ℝ) * dbar (u.fst * s n) (v.fst * s n)
      else 0
  | Sum.inl _, Sum.inr (_, false) => (1 / 10 : ℝ) * dbar u.fst v.fst
  | Sum.inr (_, false), Sum.inl _ => (1 / 10 : ℝ) * dbar v.fst u.fst
  | Sum.inl _, Sum.inr (n, true) =>
      (1 / 10 : ℝ) * min (dbar u.fst v.fst) (dbar u.fst (v.fst * s n))
  | Sum.inr (n, true), Sum.inl _ =>
      (1 / 10 : ℝ) * min (dbar v.fst u.fst) (dbar v.fst (u.fst * s n))
  | Sum.inr (n, false), Sum.inr (m, true) =>
      if n = m then (1 / 10 : ℝ) * dbar u.fst v.fst else 0
  | Sum.inr (n, true), Sum.inr (m, false) =>
      if n = m then (1 / 10 : ℝ) * dbar v.fst u.fst else 0

/-- The Malicki–Solecki metric function `ρ((x, α), (y, β))` built from `truncatedLeftDist G` and
`rigidifyingSeq G`. -/
def msDist (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] (u v : MalickiSoleckiSpace G) : ℝ :=
  baseDist u.snd v.snd + fiberDist (truncatedLeftDist G) (rigidifyingSeq G) u v

private lemma baseDist_self (α : Unit ⊕ (ℕ × Bool)) : baseDist α α = 0 := by
  rcases α with u | ⟨n, b⟩
  · rfl
  · cases b <;> simp [baseDist]

private lemma baseDist_symm (α β : Unit ⊕ (ℕ × Bool)) : baseDist α β = baseDist β α := by
  rcases α with u₁ | ⟨n, b₁⟩ <;> rcases β with u₂ | ⟨m, b₂⟩
  · rfl
  · cases b₂ <;> rfl
  · cases b₁ <;> rfl
  · cases b₁ <;> cases b₂ <;> simp only [baseDist] <;> by_cases h : n = m <;>
      simp [h, eq_comm, add_comm]

private lemma hundred_le_baseDist_of_ne {α β : Unit ⊕ (ℕ × Bool)} (h : α ≠ β) :
    100 ≤ baseDist α β := by
  rcases α with u₁ | ⟨n, b₁⟩ <;> rcases β with u₂ | ⟨m, b₂⟩
  · exact absurd (Subsingleton.elim u₁ u₂ ▸ rfl) h
  · cases b₂
    · exact hundred_le_sheetWeight_inr (m, false)
    · exact hundred_le_sheetWeight_inr (m, true)
  · cases b₁
    · exact hundred_le_sheetWeight_inr (n, false)
    · exact hundred_le_sheetWeight_inr (n, true)
  · cases b₁ <;> cases b₂ <;> simp only [baseDist]
    · have hnm : n ≠ m := fun heq ↦ h (by subst heq; rfl)
      simp only [hnm, ↓reduceIte]
      linarith [hundred_le_sheetWeight_inr (n, false), hundred_le_sheetWeight_inr (m, false)]
    · split_ifs with hnm
      · rw [linkWeight_eq]; linarith [hundred_le_pow_two_succ n]
      · linarith [hundred_le_sheetWeight_inr (n, false), hundred_le_sheetWeight_inr (m, true)]
    · split_ifs with hnm
      · rw [linkWeight_eq]; linarith [hundred_le_pow_two_succ n]
      · linarith [hundred_le_sheetWeight_inr (n, true), hundred_le_sheetWeight_inr (m, false)]
    · have hnm : n ≠ m := fun heq ↦ h (by subst heq; rfl)
      simp only [hnm, ↓reduceIte]
      linarith [hundred_le_sheetWeight_inr (n, true), hundred_le_sheetWeight_inr (m, true)]

private lemma baseDist_link_le_add (n : ℕ) :
    sheetWeight (Sum.inr (n, true)) ≤ linkWeight n + sheetWeight (Sum.inr (n, false)) ∧
      sheetWeight (Sum.inr (n, false)) ≤ linkWeight n + sheetWeight (Sum.inr (n, true)) := by
  rw [linkWeight_eq, sheetWeight_inr_true, sheetWeight_inr_false, pow_succ]
  have hp := pow_ten_pos (2 * (n + 1))
  exact ⟨by linarith, by linarith⟩

private lemma baseDist_distinct_inl_left {nb nc : ℕ} {bb bc : Bool}
    (hbc : (Sum.inr (nb, bb) : Unit ⊕ (ℕ × Bool)) ≠ Sum.inr (nc, bc)) :
    baseDist (Sum.inl ()) (Sum.inr (nc, bc)) + (1 / 10 : ℝ) ≤
      baseDist (Sum.inl ()) (Sum.inr (nb, bb)) +
        baseDist (Sum.inr (nb, bb)) (Sum.inr (nc, bc)) := by
  have h1000 (k : ℕ) : (1000 : ℝ) ≤ (10 : ℝ) ^ (2 * (k + 1) + 1) := by
    rw [pow_succ]; linarith [hundred_le_pow_two_succ k]
  cases bb <;> cases bc <;> simp only [baseDist]
  · simp [show nb ≠ nc from fun heq ↦ hbc (by subst heq; rfl)]
    linarith [hundred_le_pow_two_succ nb]
  · by_cases h : nb = nc
    · simp [h, linkWeight_eq, sheetWeight_inr_false, sheetWeight_inr_true, pow_succ]
      linarith [hundred_le_pow_two_succ nc]
    · simp [h]; linarith [hundred_le_pow_two_succ nb]
  · by_cases h : nb = nc
    · simp [h, linkWeight_eq, sheetWeight_inr_false, sheetWeight_inr_true, pow_succ]
      linarith [hundred_le_pow_two_succ nc]
    · simp [h]; linarith [h1000 nb]
  · simp [show nb ≠ nc from fun heq ↦ hbc (by subst heq; rfl)]
    linarith [h1000 nb]

private lemma baseDist_inr_inr_add_le (na nc : ℕ) (ba bc : Bool)
    (hac : (Sum.inr (na, ba) : Unit ⊕ (ℕ × Bool)) ≠ Sum.inr (nc, bc)) :
    baseDist (Sum.inr (na, ba)) (Sum.inr (nc, bc)) +
      (if hasCrossFiber (Sum.inr (na, ba)) (Sum.inr (nc, bc)) then (1 / 10 : ℝ) else 0) ≤
      sheetWeight (Sum.inr (na, ba)) + sheetWeight (Sum.inr (nc, bc)) := by
  have hlink_tight (n : ℕ) : linkWeight n + (1 / 10 : ℝ) ≤
      sheetWeight (Sum.inr (n, false)) + sheetWeight (Sum.inr (n, true)) := by
    rw [linkWeight_eq, sheetWeight_inr_false, sheetWeight_inr_true, pow_succ]
    linarith [hundred_le_pow_two_succ n]
  cases ba <;> cases bc <;> simp only [baseDist, hasCrossFiber, decide_eq_true_eq]
  · simp [show na ≠ nc from fun heq ↦ hac (by subst heq; rfl)]
  · by_cases h : na = nc <;> [subst h; simp [h]]
    simpa using hlink_tight na
  · by_cases h : na = nc <;> [subst h; simp [h]]
    rw [add_comm (sheetWeight (Sum.inr (na, true)))]; simpa using hlink_tight na
  · simp [show na ≠ nc from fun heq ↦ hac (by subst heq; rfl)]

private lemma baseDist_distinct_inr_triple {na nb nc : ℕ} {ba bb bc : Bool}
    (hab : (Sum.inr (na, ba) : Unit ⊕ (ℕ × Bool)) ≠ Sum.inr (nb, bb))
    (hbc : (Sum.inr (nb, bb) : Unit ⊕ (ℕ × Bool)) ≠ Sum.inr (nc, bc))
    (hac : (Sum.inr (na, ba) : Unit ⊕ (ℕ × Bool)) ≠ Sum.inr (nc, bc)) :
    baseDist (Sum.inr (na, ba)) (Sum.inr (nc, bc)) +
      (if hasCrossFiber (Sum.inr (na, ba)) (Sum.inr (nc, bc)) then (1 / 10 : ℝ) else 0) ≤
      baseDist (Sum.inr (na, ba)) (Sum.inr (nb, bb)) +
        baseDist (Sum.inr (nb, bb)) (Sum.inr (nc, bc)) := by
  have hlink_pair (a b : ℕ × Bool) (hfst : a.1 = b.1) (hne : a ≠ b) :
      baseDist (Sum.inr a) (Sum.inr b) = linkWeight a.1 := by
    rcases a with ⟨n, x⟩; rcases b with ⟨m, y⟩; dsimp only at hfst; subst hfst
    cases x <;> cases y <;> simp_all [baseDist]
  have hnonlink_pair (a b : ℕ × Bool) (hfst : a.1 ≠ b.1) :
      baseDist (Sum.inr a) (Sum.inr b) = sheetWeight (Sum.inr a) + sheetWeight (Sum.inr b) := by
    rcases a with ⟨n, x⟩; rcases b with ⟨m, y⟩
    cases x <;> cases y <;> simp [baseDist, hfst]
  refine (baseDist_inr_inr_add_le na nc ba bc hac).trans ?_
  by_cases h1 : na = nb
  · have h2 : nb ≠ nc := fun h2 ↦ hac (by
      have hba : ba = !bb := by cases ba <;> cases bb <;> simp_all
      have hbc' : bc = !bb := by cases bb <;> cases bc <;> simp_all
      simp [h1, h2, hba, hbc'])
    rw [hlink_pair (na, ba) (nb, bb) h1 (fun h ↦ hab (by simp [h])),
      hnonlink_pair (nb, bb) (nc, bc) h2, ← h1]
    cases bb <;> cases ba
    · exact absurd (by simp [h1]) hab
    · linarith [(baseDist_link_le_add na).1]
    · linarith [(baseDist_link_le_add na).2]
    · exact absurd (by simp [h1]) hab
  · by_cases h2 : nb = nc
    · rw [hnonlink_pair (na, ba) (nb, bb) h1,
        hlink_pair (nb, bb) (nc, bc) h2 (fun h ↦ hbc (by simp [h])), h2]
      cases bb <;> cases bc
      · exact absurd (by simp [h2]) hbc
      · linarith [(baseDist_link_le_add nc).1]
      · linarith [(baseDist_link_le_add nc).2]
      · exact absurd (by simp [h2]) hbc
    · rw [hnonlink_pair (na, ba) (nb, bb) h1, hnonlink_pair (nb, bb) (nc, bc) h2]
      linarith [hundred_le_sheetWeight_inr (nb, bb)]

private lemma baseDist_distinct_ineq {α β γ : Unit ⊕ (ℕ × Bool)}
    (hab : α ≠ β) (hbc : β ≠ γ) (hac : α ≠ γ) :
    baseDist α γ + (if hasCrossFiber α γ then (1 / 10 : ℝ) else 0) ≤
      baseDist α β + baseDist β γ := by
  cases α with
  | inl u₁ => cases β with
    | inl u₂ => exact absurd (Subsingleton.elim u₁ u₂ ▸ rfl) hab
    | inr pb => cases γ with
      | inl u₃ => exact absurd (Subsingleton.elim u₁ u₃ ▸ rfl) hac
      | inr pc =>
        rcases pb with ⟨nb, bb⟩; rcases pc with ⟨nc, bc⟩
        simpa [hasCrossFiber, Subsingleton.elim u₁ ()] using baseDist_distinct_inl_left hbc
  | inr pa => cases β with
    | inl u₂ => cases γ with
      | inl u₃ => exact absurd (Subsingleton.elim u₂ u₃ ▸ rfl) hbc
      | inr pc =>
        rcases pa with ⟨na, ba⟩; rcases pc with ⟨nc, bc⟩
        refine (baseDist_inr_inr_add_le na nc ba bc hac).trans_eq ?_
        cases ba <;> cases bc <;> rfl
    | inr pb => cases γ with
      | inl u₃ =>
        rcases pa with ⟨na, ba⟩; rcases pb with ⟨nb, bb⟩
        rw [baseDist_symm (Sum.inr (na, ba)) (Sum.inr (nb, bb)),
          baseDist_symm (Sum.inr (nb, bb)) (Sum.inl u₃),
          baseDist_symm (Sum.inr (na, ba)) (Sum.inl u₃), hasCrossFiber_comm,
          add_comm (baseDist (Sum.inr (nb, bb)) (Sum.inr (na, ba)))]
        simpa [hasCrossFiber, Subsingleton.elim u₃ ()] using baseDist_distinct_inl_left hab.symm
      | inr pc =>
        rcases pa with ⟨na, ba⟩; rcases pb with ⟨nb, bb⟩; rcases pc with ⟨nc, bc⟩
        exact baseDist_distinct_inr_triple hab hbc hac

section RawDistMetric

variable {G : Type*} [Mul G] {dbar : G → G → ℝ} (s : ℕ → G)
  (hd_nonneg : ∀ x y, 0 ≤ dbar x y) (hd_le1 : ∀ x y, dbar x y ≤ 1)
  (hd_self : ∀ x, dbar x x = 0) (hd_comm : ∀ x y, dbar x y = dbar y x)
  (hd_tri : ∀ x y z, dbar x z ≤ dbar x y + dbar y z)

include hd_nonneg in
private lemma fiberDist_nonneg (u v : MalickiSoleckiSpace G) : 0 ≤ fiberDist dbar s u v := by
  rcases u with ⟨x, α⟩; rcases v with ⟨y, β⟩
  rcases α with _ | ⟨n, b₁⟩ <;> rcases β with _ | ⟨m, b₂⟩
  · exact mul_nonneg (by norm_num) (hd_nonneg x y)
  · cases b₂ <;> [exact mul_nonneg (by norm_num) (hd_nonneg x y);
      exact mul_nonneg (by norm_num) (le_min (hd_nonneg x y) (hd_nonneg x (y * s m)))]
  · cases b₁ <;> [exact mul_nonneg (by norm_num) (hd_nonneg y x);
      exact mul_nonneg (by norm_num) (le_min (hd_nonneg y x) (hd_nonneg y (x * s n)))]
  · cases b₁ <;> cases b₂ <;> dsimp only [fiberDist] <;> split_ifs <;>
      first | exact le_rfl | exact mul_nonneg (by norm_num) (hd_nonneg _ _) |
        exact add_nonneg (mul_nonneg (by norm_num) (hd_nonneg _ _))
          (mul_nonneg (by norm_num) (hd_nonneg _ _))

include hd_le1 in
private lemma fiberDist_le_two_tenths (u v : MalickiSoleckiSpace G) :
    fiberDist dbar s u v ≤ 2 / 10 := by
  rcases u with ⟨x, α⟩; rcases v with ⟨y, β⟩
  rcases α with _ | ⟨n, b₁⟩ <;> rcases β with _ | ⟨m, b₂⟩
  · dsimp only [fiberDist]; linarith [hd_le1 x y]
  · cases b₂ <;> dsimp only [fiberDist]
    · linarith [hd_le1 x y]
    · linarith [min_le_left (dbar x y) (dbar x (y * s m)), hd_le1 x y]
  · cases b₁ <;> dsimp only [fiberDist]
    · linarith [hd_le1 y x]
    · linarith [min_le_left (dbar y x) (dbar y (x * s n)), hd_le1 y x]
  · cases b₁ <;> cases b₂ <;> dsimp only [fiberDist] <;> split_ifs <;>
      first | (norm_num; done) | linarith [hd_le1 x y] | linarith [hd_le1 y x] |
        linarith [hd_le1 x y, hd_le1 (x * s n) (y * s n)]

include hd_le1 in
private lemma fiberDist_le_of_ne {u v : MalickiSoleckiSpace G} (hne : u.snd ≠ v.snd) :
    fiberDist dbar s u v ≤ if hasCrossFiber u.snd v.snd then (1 / 10 : ℝ) else 0 := by
  rcases u with ⟨x, α⟩; rcases v with ⟨y, β⟩
  rcases α with u₁ | ⟨n, b₁⟩ <;> rcases β with u₂ | ⟨m, b₂⟩
  · exact absurd (Subsingleton.elim u₁ u₂ ▸ rfl) hne
  · cases b₂ <;> simp only [fiberDist, hasCrossFiber, ↓reduceIte]
    · linarith [hd_le1 x y]
    · linarith [min_le_left (dbar x y) (dbar x (y * s m)), hd_le1 x y]
  · cases b₁ <;> simp only [fiberDist, hasCrossFiber, ↓reduceIte]
    · linarith [hd_le1 y x]
    · linarith [min_le_left (dbar y x) (dbar y (x * s n)), hd_le1 y x]
  · cases b₁ <;> cases b₂ <;> simp only [fiberDist, hasCrossFiber, decide_eq_true_eq]
    · simp [show n ≠ m from fun h ↦ hne (by subst h; rfl)]
    · split_ifs <;> linarith [hd_le1 x y]
    · split_ifs <;> linarith [hd_le1 y x]
    · simp [show n ≠ m from fun h ↦ hne (by subst h; rfl)]

include hd_self in
private lemma rawDist_self (u : MalickiSoleckiSpace G) :
    baseDist u.snd u.snd + fiberDist dbar s u u = 0 := by
  rcases u with ⟨x, u₁ | ⟨n, b⟩⟩
  · simp [baseDist, fiberDist, hd_self]
  · cases b <;> simp [baseDist, fiberDist, hd_self]

include hd_comm in
private lemma rawDist_comm (u v : MalickiSoleckiSpace G) :
    baseDist u.snd v.snd + fiberDist dbar s u v =
      baseDist v.snd u.snd + fiberDist dbar s v u := by
  rcases u with ⟨x, α⟩; rcases v with ⟨y, β⟩
  rw [baseDist_symm α β]; congr 1
  rcases α with _ | ⟨n, b₁⟩ <;> rcases β with _ | ⟨m, b₂⟩
  · simp [fiberDist, hd_comm]
  · cases b₂ <;> simp [fiberDist]
  · cases b₁ <;> simp [fiberDist]
  · cases b₁ <;> cases b₂ <;> simp only [fiberDist] <;> by_cases h : n = m <;>
      simp [h, eq_comm, hd_comm]

include hd_nonneg hd_comm hd_tri in
private lemma fiberDist_triangle_left_eq {u v w : MalickiSoleckiSpace G} (huv : u.snd = v.snd) :
    fiberDist dbar s u w ≤ fiberDist dbar s u v + fiberDist dbar s v w := by
  rcases u with ⟨x, α⟩; rcases v with ⟨y, β⟩; rcases w with ⟨z, γ⟩
  dsimp only at huv; subst huv
  rcases α with _ | ⟨n, b₁⟩ <;> rcases γ with _ | ⟨m, b₂⟩
  · dsimp only [fiberDist]; linarith [hd_tri x y z]
  · cases b₂ <;> dsimp only [fiberDist]
    · linarith [hd_tri x y z]
    · rcases le_total (dbar y z) (dbar y (z * s m)) with h | h <;>
        [have hm := (min_le_left (dbar x z) (dbar x (z * s m))).trans (hd_tri x y z);
         have hm := (min_le_right (dbar x z) (dbar x (z * s m))).trans (hd_tri x y (z * s m))]
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  · cases b₁ <;> simp only [fiberDist, ↓reduceIte]
    · have htri := hd_tri z y x; rw [hd_comm y x] at htri; linarith
    · rcases le_total (dbar z y) (dbar z (y * s n)) with h | h
      · rw [min_eq_left h]
        have htri := hd_tri z y x; rw [hd_comm y x] at htri
        linarith [min_le_left (dbar z x) (dbar z (x * s n)), hd_nonneg (x * s n) (y * s n)]
      · rw [min_eq_right h]
        have htri := hd_tri z (y * s n) (x * s n); rw [hd_comm (y * s n) (x * s n)] at htri
        linarith [min_le_right (dbar z x) (dbar z (x * s n)), hd_nonneg x y]
  · cases b₁ <;> cases b₂ <;> dsimp only [fiberDist] <;> by_cases h : n = m
    · subst h; simp only [↓reduceIte]; linarith [hd_tri x y z]
    · simp only [h, ↓reduceIte]; linarith [hd_nonneg x y]
    · subst h; simp only [↓reduceIte]; linarith [hd_tri x y z]
    · simp only [h, ↓reduceIte]; linarith [hd_nonneg x y]
    · subst h; have htri := hd_tri z y x; rw [hd_comm y x] at htri
      simp only [↓reduceIte]; linarith [hd_nonneg (x * s n) (y * s n)]
    · simp only [h, ↓reduceIte]; linarith [hd_nonneg x y, hd_nonneg (x * s n) (y * s n)]
    · subst h; simp only [↓reduceIte]; linarith [hd_tri x y z, hd_tri (x * s n) (y * s n) (z * s n)]
    · simp only [h, ↓reduceIte]; linarith [hd_nonneg x y, hd_nonneg (x * s n) (y * s n)]

include hd_nonneg hd_le1 hd_comm hd_tri in
private lemma rawDist_triangle (u v w : MalickiSoleckiSpace G) :
    baseDist u.snd w.snd + fiberDist dbar s u w ≤
      (baseDist u.snd v.snd + fiberDist dbar s u v) +
        (baseDist v.snd w.snd + fiberDist dbar s v w) := by
  by_cases huv : u.snd = v.snd
  · rw [huv, baseDist_self, zero_add]
    linarith [fiberDist_triangle_left_eq s hd_nonneg hd_comm hd_tri huv (w := w)]
  · by_cases hvw : v.snd = w.snd
    · rw [rawDist_comm s hd_comm u w, rawDist_comm s hd_comm u v, rawDist_comm s hd_comm v w,
        ← hvw, baseDist_self, zero_add]
      linarith [fiberDist_triangle_left_eq s hd_nonneg hd_comm hd_tri hvw.symm (w := u)]
    · by_cases huw : u.snd = w.snd
      · have hbase : baseDist u.snd w.snd = 0 := huw ▸ baseDist_self u.snd
        linarith [hundred_le_baseDist_of_ne huv, hundred_le_baseDist_of_ne hvw,
          fiberDist_le_two_tenths s hd_le1 u w, fiberDist_nonneg s hd_nonneg u v,
          fiberDist_nonneg s hd_nonneg v w]
      · linarith [baseDist_distinct_ineq huv hvw huw, fiberDist_le_of_ne s hd_le1 huw,
          fiberDist_nonneg s hd_nonneg u v, fiberDist_nonneg s hd_nonneg v w]

end RawDistMetric

section MetricInstance

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [PolishSpace G]

private lemma msDist_eq_zero_iff (u v : MalickiSoleckiSpace G) :
    msDist G u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rawDist_self _ truncatedLeftDist_self u⟩
  rcases u with ⟨x, α⟩; rcases v with ⟨y, β⟩
  have hsnd : α = β := by
    by_contra hne
    have hb := hundred_le_baseDist_of_ne hne
    have hf := fiberDist_nonneg (rigidifyingSeq G) truncatedLeftDist_nonneg ⟨x, α⟩ ⟨y, β⟩
    change baseDist α β + fiberDist (truncatedLeftDist G) (rigidifyingSeq G) ⟨x, α⟩ ⟨y, β⟩ = 0 at h
    linarith
  subst hsnd
  have hf0 : fiberDist (truncatedLeftDist G) (rigidifyingSeq G) ⟨x, α⟩ ⟨y, α⟩ = 0 := by
    simpa [msDist, baseDist_self] using h
  have hfst : x = y := (truncatedLeftDist_eq_zero_iff x y).mp <| by
    rcases α with u₁ | ⟨n, b⟩
    · dsimp only [fiberDist] at hf0; linarith
    · cases b <;> simp only [fiberDist, ↓reduceIte] at hf0
      · linarith
      · linarith [truncatedLeftDist_nonneg (x * rigidifyingSeq G n) (y * rigidifyingSeq G n),
          truncatedLeftDist_nonneg x y]
  subst hfst; rfl

private lemma continuous_msDist_right_sheet (x : G) (α : Unit ⊕ (ℕ × Bool)) :
    Continuous (fun y : G ↦ msDist G ⟨x, α⟩ ⟨y, α⟩) := by
  simp only [msDist, baseDist_self, zero_add]
  rcases α with u₁ | ⟨n, b⟩
  · exact continuous_const.mul (continuous_truncatedLeftDist_right x)
  · cases b <;> simp only [fiberDist, ↓reduceIte]
    · exact continuous_const.mul (continuous_truncatedLeftDist_right x)
    · exact (continuous_const.mul (continuous_truncatedLeftDist_right x)).add
        (continuous_const.mul ((continuous_truncatedLeftDist_right (x * rigidifyingSeq G n)).comp
          (continuous_mul_const (rigidifyingSeq G n))))

private lemma isOpen_iff_msDist (S : Set (MalickiSoleckiSpace G)) :
    IsOpen S ↔ ∀ u ∈ S, ∃ ε > 0, ∀ v, msDist G u v < ε → v ∈ S := by
  constructor
  · intro hS ⟨x, α⟩ hxS
    have hpre : (homeomorphProd G).symm ⁻¹' S ∈ 𝓝 (x, α) :=
      (homeomorphProd G).symm.continuous.continuousAt.preimage_mem_nhds
        (by simpa using hS.mem_nhds hxS)
    rw [nhds_prod_eq] at hpre
    obtain ⟨U, hUx, V, hVα, hUV⟩ := Filter.mem_prod_iff.mp hpre
    obtain ⟨δ, hδ, hδU⟩ := exists_truncatedLeftDist_lt_subset hUx
    refine ⟨min (δ / 10) 100, lt_min (by positivity) (by norm_num), fun ⟨y, β⟩ hlt ↦ ?_⟩
    have hβ : α = β := by
      by_contra hne
      have hb := hundred_le_baseDist_of_ne hne
      have hf := fiberDist_nonneg (rigidifyingSeq G) truncatedLeftDist_nonneg ⟨x, α⟩ ⟨y, β⟩
      change baseDist α β +
        fiberDist (truncatedLeftDist G) (rigidifyingSeq G) ⟨x, α⟩ ⟨y, β⟩ < min (δ / 10) 100 at hlt
      linarith [min_le_right (δ / 10) 100]
    subst hβ
    have hd_le : (1 / 10 : ℝ) * truncatedLeftDist G x y ≤ msDist G ⟨x, α⟩ ⟨y, α⟩ := by
      simp only [msDist, baseDist_self, zero_add]
      rcases α with u₁ | ⟨n, b⟩
      · exact le_rfl
      · cases b <;> simp only [fiberDist, ↓reduceIte]
        · exact le_rfl
        · linarith [truncatedLeftDist_nonneg (x * rigidifyingSeq G n) (y * rigidifyingSeq G n)]
    exact hUV (Set.mk_mem_prod (hδU y (by linarith [min_le_left (δ / 10) 100]))
      (mem_of_mem_nhds hVα))
  · intro h
    refine isOpen_iff_mem_nhds.mpr fun ⟨x, α⟩ hxS ↦ ?_
    obtain ⟨ε, hε, hball⟩ := h ⟨x, α⟩ hxS
    let U : Set G := {y : G | msDist G ⟨x, α⟩ ⟨y, α⟩ < ε}
    have hxU : x ∈ U := by
      change msDist G ⟨x, α⟩ ⟨x, α⟩ < ε; rwa [msDist, rawDist_self _ truncatedLeftDist_self]
    have hprod_open : IsOpen (U ×ˢ {α}) :=
      (isOpen_Iio.preimage (continuous_msDist_right_sheet G x α)).prod (isOpen_discrete _)
    have hmem : (homeomorphProd G) ⁻¹' (U ×ˢ {α}) ∈ 𝓝 (⟨x, α⟩ : MalickiSoleckiSpace G) :=
      ((homeomorphProd G).continuous.isOpen_preimage _ hprod_open).mem_nhds ⟨hxU, rfl⟩
    refine Filter.mem_of_superset hmem fun ⟨y, β⟩ ⟨hyU, hβα⟩ ↦ ?_
    change β = α at hβα; subst hβα; exact hball ⟨y, β⟩ hyU

/-- Metric space axioms verified for `msDist G` and `instTopologicalSpace G`. -/
theorem msDist_metric_props :
    (∀ u : MalickiSoleckiSpace G, msDist G u u = 0) ∧
      (∀ u v : MalickiSoleckiSpace G, msDist G u v = msDist G v u) ∧
      (∀ u v w : MalickiSoleckiSpace G, msDist G u w ≤ msDist G u v + msDist G v w) ∧
      (∀ S : Set (MalickiSoleckiSpace G),
        IsOpen S ↔ ∀ u ∈ S, ∃ ε > 0, ∀ v, msDist G u v < ε → v ∈ S) ∧
      (∀ u v : MalickiSoleckiSpace G, msDist G u v = 0 → u = v) :=
  ⟨rawDist_self _ truncatedLeftDist_self,
    rawDist_comm _ truncatedLeftDist_comm,
    rawDist_triangle _ truncatedLeftDist_nonneg truncatedLeftDist_le_one
      truncatedLeftDist_comm truncatedLeftDist_triangle,
    isOpen_iff_msDist G,
    fun u v h ↦ (msDist_eq_zero_iff G u v).mp h⟩

/-- Metric space structure on `MalickiSoleckiSpace G` whose topology coincides definitionally with
the product topology of `G` and discrete `Unit ⊕ (ℕ × Bool)`. -/
instance instMetricSpace : MetricSpace (MalickiSoleckiSpace G) :=
  MetricSpace.ofDistTopology
    (msDist G)
    (msDist_metric_props G).1
    (msDist_metric_props G).2.1
    (msDist_metric_props G).2.2.1
    (msDist_metric_props G).2.2.2.1
    (msDist_metric_props G).2.2.2.2

/-- The topology induced by `instMetricSpace` equals the product topology of `G` and discrete
`Unit ⊕ (ℕ × Bool)` pulled back along `toProdEquiv G`. -/
theorem metric_toTopologicalSpace_eq :
    (instMetricSpace G).toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced (toProdEquiv G) inferInstance := rfl

lemma dist_def (u v : MalickiSoleckiSpace G) : dist u v = msDist G u v := rfl

private lemma dist_inl_inr_false (x y : G) (n : ℕ) :
    dist (⟨x, Sum.inl ()⟩ : MalickiSoleckiSpace G) ⟨y, Sum.inr (n, false)⟩ =
      (10 : ℝ) ^ (2 * (n + 1)) + (1 / 10 : ℝ) * truncatedLeftDist G x y := by
  simp [dist_def, msDist, baseDist, fiberDist]

private lemma dist_inl_inr_true (x y : G) (n : ℕ) :
    dist (⟨x, Sum.inl ()⟩ : MalickiSoleckiSpace G) ⟨y, Sum.inr (n, true)⟩ =
      (10 : ℝ) ^ (2 * (n + 1) + 1) +
        (1 / 10 : ℝ) * min (truncatedLeftDist G x y)
          (truncatedLeftDist G x (y * rigidifyingSeq G n)) := by
  simp [dist_def, msDist, baseDist, fiberDist]

private lemma dist_inr_false_true (x y : G) (n : ℕ) :
    dist (⟨x, Sum.inr (n, false)⟩ : MalickiSoleckiSpace G) ⟨y, Sum.inr (n, true)⟩ =
      linkWeight n + (1 / 10 : ℝ) * truncatedLeftDist G x y := by
  simp [dist_def, msDist, baseDist, fiberDist]

end MetricInstance

end MetricConstruction

section Rigidity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [PolishSpace G]

/-- Left multiplication `(x, α) ↦ (g * x, α)` as an isometric equivalence of
`MalickiSoleckiSpace G`. -/
@[expose]
def leftMulIsometry (g : G) : MalickiSoleckiSpace G ≃ᵢ MalickiSoleckiSpace G where
  toFun p := ⟨g * p.fst, p.snd⟩
  invFun p := ⟨g⁻¹ * p.fst, p.snd⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    rcases u with ⟨x, α⟩; rcases v with ⟨y, β⟩
    simp only [dist_def, msDist]; congr 1
    rcases α with u₁ | ⟨n, b₁⟩ <;> rcases β with u₂ | ⟨m, b₂⟩
    · simp [fiberDist, truncatedLeftDist_mul_left]
    · cases b₂ <;> simp [fiberDist, truncatedLeftDist_mul_left, mul_assoc]
    · cases b₁ <;> simp [fiberDist, truncatedLeftDist_mul_left, mul_assoc]
    · cases b₁ <;> cases b₂ <;> simp only [fiberDist] <;> split_ifs <;>
        simp [truncatedLeftDist_mul_left, mul_assoc]

lemma leftMulIsometry_def (g : G) (p : MalickiSoleckiSpace G) :
    leftMulIsometry g p = ⟨g * p.fst, p.snd⟩ := rfl

@[simp, grind =]
theorem leftMulIsometry_apply (g x : G) (α : Unit ⊕ (ℕ × Bool)) :
    leftMulIsometry g ⟨x, α⟩ = ⟨g * x, α⟩ := rfl

@[simp]
theorem leftMulIsometry_symm (g : G) :
    (leftMulIsometry g).symm = leftMulIsometry g⁻¹ := by ext ⟨x, α⟩ <;> rfl

@[simp, grind =]
theorem leftMulIsometry_symm_apply (g x : G) (α : Unit ⊕ (ℕ × Bool)) :
    (leftMulIsometry g).symm ⟨x, α⟩ = ⟨g⁻¹ * x, α⟩ := rfl

@[simp]
theorem leftMulIsometry_one : leftMulIsometry (1 : G) = 1 := by ext ⟨x, α⟩ <;> simp

@[simp]
theorem leftMulIsometry_mul (g h : G) :
    leftMulIsometry (g * h) = leftMulIsometry g * leftMulIsometry h := by
  ext ⟨x, α⟩ <;> simp [IsometryEquiv.mul_apply, mul_assoc]

/-- Continuity of `leftMulIsometry : G → (MalickiSoleckiSpace G ≃ᵢ MalickiSoleckiSpace G)` in the
compact-open (pointwise-convergence) topology. -/
theorem continuous_leftMulIsometry : Continuous (leftMulIsometry (G := G)) := by
  rw [IsometryEquiv.continuous_iff]
  intro ⟨x, α⟩
  exact (continuous_mk_sheet α).comp (continuous_id.mul continuous_const)

private lemma eq_of_dist_eq_pow_ten_aux {x y : G} {u₁ : Unit} {m : ℕ} {b₂ : Bool} {k : ℕ}
    (hdist : dist (⟨x, Sum.inl u₁⟩ : MalickiSoleckiSpace G) ⟨y, Sum.inr (m, b₂)⟩ =
      (10 : ℝ) ^ k) :
    (k = 2 * (m + 1) ∧ b₂ = false ∧ x = y) ∨
      (k = 2 * (m + 1) + 1 ∧ b₂ = true ∧ (x = y ∨ x = y * rigidifyingSeq G m)) := by
  rw [dist_def, msDist] at hdist
  cases b₂
  · have h0 : 0 ≤ (1 / 10 : ℝ) * truncatedLeftDist G x y :=
      mul_nonneg (by norm_num) (truncatedLeftDist_nonneg x y)
    simp only [baseDist, fiberDist, sheetWeight_inr_false] at hdist
    have h1 : (1 / 10 : ℝ) * truncatedLeftDist G x y ≤ 1 / 10 := by
      linarith [truncatedLeftDist_le_one x y]
    obtain ⟨hm, hr0⟩ := (pow_ten_add_small_eq_iff h0 h1).mp hdist
    exact Or.inl ⟨hm.symm, rfl, (truncatedLeftDist_eq_zero_iff x y).mp (by linarith)⟩
  · have h0 : 0 ≤ (1 / 10 : ℝ) * min (truncatedLeftDist G x y)
        (truncatedLeftDist G x (y * rigidifyingSeq G m)) :=
      mul_nonneg (by norm_num)
        (le_min (truncatedLeftDist_nonneg _ _) (truncatedLeftDist_nonneg _ _))
    have h1 : (1 / 10 : ℝ) * min (truncatedLeftDist G x y)
        (truncatedLeftDist G x (y * rigidifyingSeq G m)) ≤ 1 / 10 := by
      linarith [min_le_left (truncatedLeftDist G x y)
        (truncatedLeftDist G x (y * rigidifyingSeq G m)), truncatedLeftDist_le_one x y]
    simp only [baseDist, fiberDist, sheetWeight_inr_true] at hdist
    obtain ⟨hm, hr0⟩ := (pow_ten_add_small_eq_iff h0 h1).mp hdist
    have hmin0 : min (truncatedLeftDist G x y)
        (truncatedLeftDist G x (y * rigidifyingSeq G m)) = 0 := by linarith
    have hor : truncatedLeftDist G x y = 0 ∨
        truncatedLeftDist G x (y * rigidifyingSeq G m) = 0 := by
      rcases le_total (truncatedLeftDist G x y)
          (truncatedLeftDist G x (y * rigidifyingSeq G m)) with hle | hle
      · exact Or.inl (by rwa [min_eq_left hle] at hmin0)
      · exact Or.inr (by rwa [min_eq_right hle] at hmin0)
    rw [truncatedLeftDist_eq_zero_iff, truncatedLeftDist_eq_zero_iff] at hor
    exact Or.inr ⟨hm.symm, rfl, hor⟩

private lemma eq_of_dist_eq_pow_ten {u v : MalickiSoleckiSpace G} {k : ℕ} (hk : 2 ≤ k)
    (hdist : dist u v = (10 : ℝ) ^ k) :
    (∃ n, k = 2 * (n + 1) ∧
      ((u.snd = Sum.inl () ∧ v = ⟨u.fst, Sum.inr (n, false)⟩) ∨
       (v.snd = Sum.inl () ∧ u = ⟨v.fst, Sum.inr (n, false)⟩))) ∨
    (∃ n, k = 2 * (n + 1) + 1 ∧
      ((u.snd = Sum.inl () ∧ v.snd = Sum.inr (n, true) ∧
        (u.fst = v.fst ∨ u.fst = v.fst * rigidifyingSeq G n)) ∨
       (v.snd = Sum.inl () ∧ u.snd = Sum.inr (n, true) ∧
        (v.fst = u.fst ∨ v.fst = u.fst * rigidifyingSeq G n)))) := by
  rcases u with ⟨x, α⟩; rcases v with ⟨y, β⟩
  have hk100 : (100 : ℝ) ≤ (10 : ℝ) ^ k :=
    (show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hk)
  have hne_sheet : α ≠ β := by
    rintro rfl
    rw [dist_def, msDist, baseDist_self, zero_add] at hdist
    have hle := fiberDist_le_two_tenths (rigidifyingSeq G) truncatedLeftDist_le_one ⟨x, α⟩ ⟨y, α⟩
    linarith
  rcases α with u₁ | ⟨n, b₁⟩ <;> rcases β with u₂ | ⟨m, b₂⟩
  · exact absurd (Subsingleton.elim u₁ u₂ ▸ rfl) hne_sheet
  · rcases eq_of_dist_eq_pow_ten_aux hdist with ⟨hk_eq, rfl, rfl⟩ | ⟨hk_eq, rfl, hor⟩
    · exact Or.inl ⟨m, hk_eq, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨m, hk_eq, Or.inl ⟨rfl, rfl, hor⟩⟩
  · rw [dist_comm] at hdist
    rcases eq_of_dist_eq_pow_ten_aux hdist with ⟨hk_eq, rfl, rfl⟩ | ⟨hk_eq, rfl, hor⟩
    · exact Or.inl ⟨n, hk_eq, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨n, hk_eq, Or.inr ⟨rfl, rfl, hor⟩⟩
  · exfalso
    rw [dist_def, msDist] at hdist
    obtain ⟨ka, _, hka⟩ := sheetWeight_inr_exp (n, b₁)
    obtain ⟨kb, _, hkb⟩ := sheetWeight_inr_exp (m, b₂)
    have hneq_case : (b₁ = b₂ ∨ n ≠ m) → False := fun hor ↦ by
      have hnm : n ≠ m := hor.elim (fun h ↦ fun h' ↦ hne_sheet (by subst h; subst h'; rfl)) id
      cases b₁ <;> cases b₂ <;> simp only [baseDist, fiberDist, hnm, ↓reduceIte, add_zero] at hdist
      all_goals exact pow_ten_add_pow_ten_ne ka kb k (hka ▸ hkb ▸ hdist)
    cases b₁ <;> cases b₂
    · exact hneq_case (Or.inl rfl)
    · by_cases hnm : n = m
      · subst hnm; simp only [baseDist, fiberDist, ↓reduceIte] at hdist
        exact linkWeight_add_small_ne_pow_ten n k
          (mul_nonneg (by norm_num) (truncatedLeftDist_nonneg x y))
          (by linarith [truncatedLeftDist_le_one x y]) hdist
      · exact hneq_case (Or.inr hnm)
    · by_cases hnm : n = m
      · subst hnm; simp only [baseDist, fiberDist, ↓reduceIte] at hdist
        exact linkWeight_add_small_ne_pow_ten n k
          (mul_nonneg (by norm_num) (truncatedLeftDist_nonneg y x))
          (by linarith [truncatedLeftDist_le_one y x]) hdist
      · exact hneq_case (Or.inr hnm)
    · exact hneq_case (Or.inl rfl)

/-- **Malicki–Solecki rigidity**: every isometric equivalence `Ψ` of `MalickiSoleckiSpace G`
coincides with `leftMulIsometry g` for `g = (Ψ ⟨1, Sum.inl ()⟩).fst`. -/
theorem eq_leftMulIsometry_of_isometryEquiv
    (Ψ : MalickiSoleckiSpace G ≃ᵢ MalickiSoleckiSpace G) :
    Ψ = leftMulIsometry (Ψ ⟨1, Sum.inl ()⟩).fst := by
  let ψ₀ : G → G := fun x ↦ (Ψ ⟨x, Sum.inl ()⟩).fst
  have hbase_sheet (x : G) : (Ψ ⟨x, Sum.inl ()⟩).snd = Sum.inl () := by
    have hd0 : dist (Ψ ⟨x, Sum.inl ()⟩) (Ψ ⟨x, Sum.inr (0, false)⟩) = (10 : ℝ) ^ 2 := by
      rw [Ψ.dist_eq, dist_inl_inr_false, truncatedLeftDist_self]; norm_num
    have hd1 : dist (Ψ ⟨x, Sum.inl ()⟩) (Ψ ⟨x, Sum.inr (1, false)⟩) = (10 : ℝ) ^ 4 := by
      rw [Ψ.dist_eq, dist_inl_inr_false, truncatedLeftDist_self]; norm_num
    rcases eq_of_dist_eq_pow_ten (by norm_num) hd0 with ⟨n0, hn0, hcase0⟩ | ⟨n0, hn0, _⟩
    · have hn0' : n0 = 0 := by omega
      subst hn0'
      rcases eq_of_dist_eq_pow_ten (by norm_num) hd1 with ⟨n1, hn1, hcase1⟩ | ⟨n1, hn1, _⟩
      · have hn1' : n1 = 1 := by omega
        subst hn1'
        rcases hcase0 with ⟨h, _⟩ | ⟨_, hu0⟩
        · exact h
        · rcases hcase1 with ⟨h, _⟩ | ⟨_, hu1⟩
          · exact h
          · have h := (congrArg snd hu0).symm.trans (congrArg snd hu1)
            simp at h
      · omega
    · omega
  have hA_sheet (x : G) (n : ℕ) : Ψ ⟨x, Sum.inr (n, false)⟩ = ⟨ψ₀ x, Sum.inr (n, false)⟩ := by
    have hd : dist (Ψ ⟨x, Sum.inl ()⟩) (Ψ ⟨x, Sum.inr (n, false)⟩) =
        (10 : ℝ) ^ (2 * (n + 1)) := by
      rw [Ψ.dist_eq, dist_inl_inr_false, truncatedLeftDist_self]; ring
    rcases eq_of_dist_eq_pow_ten (by omega) hd with ⟨m, hm, hcase⟩ | ⟨m, hm, _⟩
    · have hmn : m = n := by omega
      subst hmn
      rcases hcase with ⟨_, hv⟩ | ⟨_, huv⟩
      · exact hv
      · exfalso; have h := hbase_sheet x; rw [huv] at h; simp at h
    · omega
  have hB_sheet (x : G) (n : ℕ) : Ψ ⟨x, Sum.inr (n, true)⟩ = ⟨ψ₀ x, Sum.inr (n, true)⟩ := by
    have hd : dist (Ψ ⟨x, Sum.inl ()⟩) (Ψ ⟨x, Sum.inr (n, true)⟩) =
        (10 : ℝ) ^ (2 * (n + 1) + 1) := by
      rw [Ψ.dist_eq, dist_inl_inr_true, truncatedLeftDist_self,
        min_eq_left (truncatedLeftDist_nonneg _ _)]; ring
    have hsnd : (Ψ ⟨x, Sum.inr (n, true)⟩).snd = Sum.inr (n, true) := by
      rcases eq_of_dist_eq_pow_ten (by omega) hd with ⟨m, hm, _⟩ | ⟨m, hm, hcase⟩
      · omega
      · have hmn : m = n := by omega
        subst hmn
        rcases hcase with ⟨_, hvsnd, _⟩ | ⟨_, husnd, _⟩
        · exact hvsnd
        · exfalso; have h := hbase_sheet x; rw [husnd] at h; simp at h
    have hlink : dist (Ψ ⟨x, Sum.inr (n, false)⟩) (Ψ ⟨x, Sum.inr (n, true)⟩) = linkWeight n := by
      rw [Ψ.dist_eq, dist_inr_false_true, truncatedLeftDist_self]; ring
    have hB_eq : Ψ ⟨x, Sum.inr (n, true)⟩ = ⟨(Ψ ⟨x, Sum.inr (n, true)⟩).fst, Sum.inr (n, true)⟩ :=
      MalickiSoleckiSpace.ext rfl hsnd
    rw [hA_sheet x n, hB_eq, dist_inr_false_true] at hlink
    have hd0 : truncatedLeftDist G (ψ₀ x) (Ψ ⟨x, Sum.inr (n, true)⟩).fst = 0 := by linarith
    have hfst : ψ₀ x = (Ψ ⟨x, Sum.inr (n, true)⟩).fst := (truncatedLeftDist_eq_zero_iff _ _).mp hd0
    rw [← hfst] at hB_eq; exact hB_eq
  have hseq_mul (x : G) (n : ℕ) : ψ₀ (x * rigidifyingSeq G n) = ψ₀ x * rigidifyingSeq G n := by
    have hd : dist (Ψ ⟨x * rigidifyingSeq G n, Sum.inl ()⟩) (Ψ ⟨x, Sum.inr (n, true)⟩) =
        (10 : ℝ) ^ (2 * (n + 1) + 1) := by
      rw [Ψ.dist_eq, dist_inl_inr_true, truncatedLeftDist_self,
        min_eq_right (truncatedLeftDist_nonneg _ _)]; ring
    have h0_eq : Ψ ⟨x * rigidifyingSeq G n, Sum.inl ()⟩ =
        ⟨ψ₀ (x * rigidifyingSeq G n), Sum.inl ()⟩ :=
      MalickiSoleckiSpace.ext rfl (hbase_sheet (x * rigidifyingSeq G n))
    rw [h0_eq, hB_sheet x n] at hd
    rcases eq_of_dist_eq_pow_ten (by omega) hd with ⟨m, hm, _⟩ | ⟨m, hm, hcase⟩
    · omega
    · have hmn : m = n := by omega
      subst hmn
      rcases hcase with ⟨_, _, hor⟩ | ⟨habs, _⟩
      · rcases hor with heq | heq
        · rcases subsingleton_or_nontrivial G with hss | _
          · exact Subsingleton.elim _ _
          · exfalso
            have hne_pt : (⟨x * rigidifyingSeq G m, Sum.inl ()⟩ : MalickiSoleckiSpace G) ≠
                ⟨x, Sum.inl ()⟩ := by
              intro hpt; have hfst := congrArg fst hpt
              simp only [mul_eq_left] at hfst; exact rigidifyingSeq_ne_one G m hfst
            exact hne_pt (Ψ.injective (MalickiSoleckiSpace.ext (by simpa [ψ₀] using heq)
              ((hbase_sheet (x * rigidifyingSeq G m)).trans (hbase_sheet x).symm)))
        · exact heq
      · simp at habs
  have hψ₀_cont : Continuous ψ₀ := continuous_fst.comp (Ψ.continuous.comp (continuous_mk_sheet _))
  have hmul_all (x h : G) : ψ₀ (x * h) = ψ₀ x * h := by
    have hfun : (fun z : G ↦ ψ₀ (x * z)) = (fun z : G ↦ ψ₀ x * z) := by
      refine Continuous.ext_on (dense_singleton_union_range_rigidifyingSeq G)
        (hψ₀_cont.comp (continuous_const.mul continuous_id))
        (continuous_const.mul continuous_id) ?_
      rintro z (rfl | ⟨n, rfl⟩)
      · simp
      · exact hseq_mul x n
    exact congrFun hfun h
  ext ⟨x, α⟩
  · have hmul1 : ψ₀ x = ψ₀ 1 * x := by simpa using hmul_all 1 x
    rcases α with u₁ | ⟨n, b⟩
    · have h0 : Ψ ⟨x, Sum.inl u₁⟩ = ⟨ψ₀ x, Sum.inl u₁⟩ :=
        MalickiSoleckiSpace.ext rfl ((hbase_sheet x).trans (Subsingleton.elim () u₁ ▸ rfl))
      simp [ψ₀, hmul1]
    · cases b
      · rw [hA_sheet x n]; simp [hmul1, ψ₀]
      · rw [hB_sheet x n]; simp [hmul1, ψ₀]
  · rcases α with u₁ | ⟨n, b⟩
    · exact (hbase_sheet x).trans (Subsingleton.elim () u₁ ▸ rfl)
    · cases b
      · rw [hA_sheet x n]; rfl
      · rw [hB_sheet x n]; rfl

end Rigidity

end MalickiSoleckiSpace

/-- **Malicki–Solecki theorem**: every locally compact Polish topological group `G` is
topologically isomorphic (`≃ₜ*`) to the full isometry group
`MalickiSoleckiSpace G ≃ᵢ MalickiSoleckiSpace G` equipped with the compact-open (equivalently,
pointwise-convergence) topology of `TauCeti.Topology.MetricSpace.Isometry.Group`. -/
@[expose]
def malickiSoleckiEquiv (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] :
    G ≃ₜ* (MalickiSoleckiSpace G ≃ᵢ MalickiSoleckiSpace G) where
  toFun := MalickiSoleckiSpace.leftMulIsometry
  invFun Ψ := (Ψ ⟨1, Sum.inl ()⟩).fst
  left_inv g := by simp
  right_inv Ψ := (MalickiSoleckiSpace.eq_leftMulIsometry_of_isometryEquiv Ψ).symm
  map_mul' := MalickiSoleckiSpace.leftMulIsometry_mul
  continuous_toFun := MalickiSoleckiSpace.continuous_leftMulIsometry
  continuous_invFun := MalickiSoleckiSpace.continuous_fst.comp
    ((continuous_apply (⟨1, Sum.inl ()⟩ : MalickiSoleckiSpace G)).comp
      IsometryEquiv.isInducing_coe.continuous)

lemma malickiSoleckiEquiv_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] (g : G) :
    malickiSoleckiEquiv G g = MalickiSoleckiSpace.leftMulIsometry g := rfl

@[simp, grind =]
theorem malickiSoleckiEquiv_apply (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] (g : G)
    (p : MalickiSoleckiSpace G) :
    malickiSoleckiEquiv G g p = ⟨g * p.fst, p.snd⟩ := rfl

@[simp, grind =]
theorem malickiSoleckiEquiv_symm_apply (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G]
    (Ψ : MalickiSoleckiSpace G ≃ᵢ MalickiSoleckiSpace G) :
    (malickiSoleckiEquiv G).symm Ψ = (Ψ ⟨1, Sum.inl ()⟩).fst := rfl

/-- **Malicki–Solecki theorem (existential form)**: every locally compact Polish topological group
`G` is topologically isomorphic (`≃ₜ*`) to the full isometry group of a locally compact Polish
metric space `X` in the same universe. -/
theorem exists_locallyCompact_polish_metricSpace_isometryEquiv (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] :
    ∃ (X : Type u) (_ : MetricSpace X),
      LocallyCompactSpace X ∧ PolishSpace X ∧ Nonempty (G ≃ₜ* (X ≃ᵢ X)) :=
  ⟨MalickiSoleckiSpace G, inferInstance, inferInstance, inferInstance, ⟨malickiSoleckiEquiv G⟩⟩

section Witnesses

/-- Non-vacuity witness on `Multiplicative ℝ`: `MalickiSoleckiSpace (Multiplicative ℝ)` is a
noncompact, locally compact Polish metric space whose isometry group is topologically isomorphic
to `Multiplicative ℝ`. -/
theorem malickiSolecki_witness_multiplicative_real :
    PolishSpace (Multiplicative ℝ) ∧
      LocallyCompactSpace (MalickiSoleckiSpace (Multiplicative ℝ)) ∧
      ¬ CompactSpace (MalickiSoleckiSpace (Multiplicative ℝ)) ∧
      Nonempty ((Multiplicative ℝ) ≃ₜ*
        (MalickiSoleckiSpace (Multiplicative ℝ) ≃ᵢ MalickiSoleckiSpace (Multiplicative ℝ))) := by
  have hpol : PolishSpace (Multiplicative ℝ) :=
    (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm.isClosedEmbedding.polishSpace
  refine ⟨hpol, inferInstance, fun hcomp ↦ ?_, ⟨malickiSoleckiEquiv (Multiplicative ℝ)⟩⟩
  have hcomp_real : CompactSpace ℝ := by
    have hsurj : Function.Surjective
        (fun p : MalickiSoleckiSpace (Multiplicative ℝ) ↦ Multiplicative.toAdd p.fst) :=
      fun r ↦ ⟨⟨Multiplicative.ofAdd r, Sum.inl ()⟩, rfl⟩
    have hcont : Continuous
        (fun p : MalickiSoleckiSpace (Multiplicative ℝ) ↦ Multiplicative.toAdd p.fst) :=
      continuous_toAdd.comp MalickiSoleckiSpace.continuous_fst
    exact ⟨by simpa [hsurj.range_eq] using isCompact_range hcont⟩
  exact not_compactSpace_iff.mpr inferInstance hcomp_real

/-- Compact connected witness on `Circle`: `MalickiSoleckiSpace Circle` is a locally compact Polish
metric space whose isometry group is topologically isomorphic to `Circle`. -/
theorem malickiSolecki_witness_circle :
    PolishSpace Circle ∧
      LocallyCompactSpace (MalickiSoleckiSpace Circle) ∧
      Nonempty (Circle ≃ₜ* (MalickiSoleckiSpace Circle ≃ᵢ MalickiSoleckiSpace Circle)) := by
  have hpol : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  exact ⟨hpol, inferInstance, ⟨malickiSoleckiEquiv Circle⟩⟩

/-- Orientation-reversing negation `x ↦ -x` as an isometric equivalence of Euclidean `ℝ`. -/
@[expose]
def realNegIsometry : ℝ ≃ᵢ ℝ where
  toEquiv := Equiv.neg ℝ
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]

@[simp, grind =]
theorem realNegIsometry_apply (x : ℝ) : realNegIsometry x = -x := rfl

/-- Sharpness witness: on `ℝ` with the standard Euclidean metric, `x ↦ -x` is an isometry not in
the left-translation group `x ↦ g + x`. -/
theorem not_translation_neg_real : ¬ ∃ g : ℝ, ∀ x : ℝ, realNegIsometry x = g + x := by
  rintro ⟨g, hg⟩
  have h0 : (0 : ℝ) = g := by simpa using hg 0
  have h1 : (-1 : ℝ) = g + 1 := hg 1
  linarith

/-- Sharpness witness (structural): `Multiplicative ℝ` is not even abstractly group-isomorphic to
the Euclidean isometry group `ℝ ≃ᵢ ℝ`, because `realNegIsometry` has order `2` while
`Multiplicative ℝ` has no nontrivial involution. -/
theorem isEmpty_multiplicative_real_mulEquiv_isometryEquiv :
    IsEmpty ((Multiplicative ℝ) ≃* (ℝ ≃ᵢ ℝ)) := by
  refine ⟨fun e ↦ ?_⟩
  let x : Multiplicative ℝ := e.symm realNegIsometry
  have hx2 : x ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one, show e x = realNegIsometry from e.apply_symm_apply _]
    ext t
    simp [sq, IsometryEquiv.mul_apply]
  have hx1 : x = 1 := by
    have hadd : (2 : ℝ) * Multiplicative.toAdd x = 0 := by
      have := congrArg Multiplicative.toAdd hx2
      simpa [sq, toAdd_mul] using this
    have h0 : Multiplicative.toAdd x = 0 := by linarith
    exact Multiplicative.toAdd.injective h0
  have hneg : realNegIsometry = 1 := by
    have := congrArg e hx1
    simpa [x] using this
  have hval := DFunLike.congr_fun hneg 1
  norm_num at hval

end Witnesses

end TopologicalGroup
