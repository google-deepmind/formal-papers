module

public import PaperLib.Topology.Metrizable.HilbertCube

/-!
# Toruńczyk's Disjoint-Maps Property

This module develops Toruńczyk's disjoint-maps property (`HasTorunczykDisjointMapsProperty`) on
pseudo-metric spaces: every pair of continuous maps $f, g : Q \to X$ from the Hilbert cube
$Q = [0, 1]^{\mathbb{N}}$ can be uniformly $\varepsilon$-approximated by continuous maps
$f', g' : Q \to X$ with disjoint images. We establish equivalent characterizations via uniform
suprema, pointwise strict and non-strict bounds, two-sheeted maps on $Q \times \mathrm{Bool}$, and
finite cubes $[0, 1]^n$, prove compact-homeomorphism invariance and Cartesian product absorption,
and exhibit nontrivial witnesses on $Q$ and $[0, 1]$ (deducing $[0, 1] \not\simeq_t Q$).

## Main declarations

- `TopologicalSpace.HasTorunczykDisjointMapsProperty`,
  `TopologicalSpace.hasTorunczykDisjointMapsProperty_iff`: Toruńczyk's disjoint-maps property.
- `TopologicalSpace.csSup_range_dist_lt_iff`,
  `TopologicalSpace.hasTorunczykDisjointMapsProperty_iff_forall_dist_lt`,
  `TopologicalSpace.hasTorunczykDisjointMapsProperty_iff_prod_bool`,
  `TopologicalSpace.hasTorunczykDisjointMapsProperty_iff_forall_finCube`: equivalent formulations.
- `TopologicalSpace.HasTorunczykDisjointMapsProperty.of_homeomorph`,
  `TopologicalSpace.HasTorunczykDisjointMapsProperty.prod_left`,
  `TopologicalSpace.HasTorunczykDisjointMapsProperty.prod_right`: homeomorphism invariance and
  Cartesian product absorption.
- `TopologicalSpace.hasTorunczykDisjointMapsProperty_hilbertCube`,
  `TopologicalSpace.hasTorunczykDisjointMapsProperty_of_homeomorph_hilbertCube`,
  `TopologicalSpace.hasTorunczykDisjointMapsProperty_of_nonempty_homeomorph_hilbertCube`,
  `TopologicalSpace.not_hasTorunczykDisjointMapsProperty_unitInterval`,
  `TopologicalSpace.not_nonempty_unitInterval_homeomorph_hilbertCube`,
  `TopologicalSpace.exists_nontrivial_hasTorunczykDisjointMapsProperty`,
  `TopologicalSpace.exists_nontrivial_not_hasTorunczykDisjointMapsProperty`: positive and negative
  nontrivial compact metric witnesses and $[0, 1] \not\simeq_t Q$.
-/

@[expose] public section

open Function Metric Set Topology

namespace TopologicalSpace

section Characterizations

/-- A pseudo-metric space $X$ satisfies *Toruńczyk's disjoint-maps property* if for every
$\varepsilon > 0$ and every pair of continuous maps $f, g : Q \to X$ from the Hilbert cube
$Q = [0, 1]^{\mathbb{N}}$, there exist continuous maps $f', g' : Q \to X$ with disjoint images
whose uniform sup-distances from $f$ and $g$ are strictly less than $\varepsilon$. -/
def HasTorunczykDisjointMapsProperty (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ f g : HilbertCube → X, Continuous f → Continuous g →
    ∃ f' g' : HilbertCube → X, Continuous f' ∧ Continuous g' ∧
      sSup (Set.range fun z ↦ dist (f z) (f' z)) < ε ∧
      sSup (Set.range fun z ↦ dist (g z) (g' z)) < ε ∧ Disjoint (Set.range f') (Set.range g')

/-- Definitional characterization of `TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
@[grind =]
lemma hasTorunczykDisjointMapsProperty_iff (X : Type*) [PseudoMetricSpace X] :
    HasTorunczykDisjointMapsProperty X ↔
      ∀ ε : ℝ, 0 < ε → ∀ f g : HilbertCube → X, Continuous f → Continuous g →
        ∃ f' g' : HilbertCube → X, Continuous f' ∧ Continuous g' ∧
          sSup (Set.range fun z ↦ dist (f z) (f' z)) < ε ∧
          sSup (Set.range fun z ↦ dist (g z) (g' z)) < ε ∧
          Disjoint (Set.range f') (Set.range g') := Iff.rfl

/-- Characterization of `TopologicalSpace.HasTorunczykDisjointMapsProperty` with empty range
intersection $\mathrm{range}(f') \cap \mathrm{range}(g') = \emptyset$. -/
theorem hasTorunczykDisjointMapsProperty_iff_inter_eq_empty (X : Type*) [PseudoMetricSpace X] :
    HasTorunczykDisjointMapsProperty X ↔
      ∀ ε : ℝ, 0 < ε → ∀ f g : HilbertCube → X, Continuous f → Continuous g →
        ∃ f' g' : HilbertCube → X, Continuous f' ∧ Continuous g' ∧
          sSup (Set.range fun z ↦ dist (f z) (f' z)) < ε ∧
          sSup (Set.range fun z ↦ dist (g z) (g' z)) < ε ∧
          Set.range f' ∩ Set.range g' = ∅ := by
  simp only [hasTorunczykDisjointMapsProperty_iff, disjoint_iff_inter_eq_empty]

/-- Because `TopologicalSpace.HilbertCube` is nonempty and compact, for continuous maps
$f, f' : Q \to X$ into a pseudo-metric space $X$, $\sup_{z \in Q} \mathrm{dist}(f(z), f'(z)) <
\varepsilon$ holds if and only if $\mathrm{dist}(f(z), f'(z)) < \varepsilon$ for all $z \in Q$. -/
theorem csSup_range_dist_lt_iff {X : Type*} [PseudoMetricSpace X] {f f' : HilbertCube → X}
    (hf : Continuous f) (hf' : Continuous f') {ε : ℝ} :
    sSup (Set.range fun z ↦ dist (f z) (f' z)) < ε ↔
      ∀ z : HilbertCube, dist (f z) (f' z) < ε := by
  have hcomp : IsCompact (Set.range fun z ↦ dist (f z) (f' z)) := isCompact_range (hf.dist hf')
  refine ⟨fun hlt z ↦ lt_of_le_of_lt (le_csSup hcomp.bddAbove ⟨z, rfl⟩) hlt, fun hall ↦ ?_⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn ⟨hilbertCubeZero, mem_univ _⟩
    (hf.dist hf').continuousOn
  refine lt_of_le_of_lt (csSup_le ⟨_, hilbertCubeZero, rfl⟩ ?_) (hall z₀)
  rintro _ ⟨z, rfl⟩; exact hz₀ (mem_univ z)

/-- Pointwise strict-inequality characterization of
`TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem hasTorunczykDisjointMapsProperty_iff_forall_dist_lt (X : Type*) [PseudoMetricSpace X] :
    HasTorunczykDisjointMapsProperty X ↔
      ∀ ε : ℝ, 0 < ε → ∀ f g : HilbertCube → X, Continuous f → Continuous g →
        ∃ f' g' : HilbertCube → X, Continuous f' ∧ Continuous g' ∧
          (∀ z : HilbertCube, dist (f z) (f' z) < ε) ∧
          (∀ z : HilbertCube, dist (g z) (g' z) < ε) ∧ Disjoint (Set.range f') (Set.range g') := by
  rw [hasTorunczykDisjointMapsProperty_iff]
  refine forall₂_congr fun ε _ ↦ forall₄_congr fun f g hf hg ↦ exists₂_congr fun f' g' ↦
    ⟨fun ⟨hf', hg', hdf, hdg, hdisj⟩ ↦ ⟨hf', hg', (csSup_range_dist_lt_iff hf hf').mp hdf,
      (csSup_range_dist_lt_iff hg hg').mp hdg, hdisj⟩,
    fun ⟨hf', hg', hdf, hdg, hdisj⟩ ↦ ⟨hf', hg', (csSup_range_dist_lt_iff hf hf').mpr hdf,
      (csSup_range_dist_lt_iff hg hg').mpr hdg, hdisj⟩⟩

/-- Pointwise non-strict $\varepsilon$-closeness characterization of
`TopologicalSpace.HasTorunczykDisjointMapsProperty` with empty range intersection. -/
theorem hasTorunczykDisjointMapsProperty_iff_forall_dist_le (X : Type*) [PseudoMetricSpace X] :
    HasTorunczykDisjointMapsProperty X ↔
      ∀ ε : ℝ, 0 < ε → ∀ f g : HilbertCube → X, Continuous f → Continuous g →
        ∃ f' g' : HilbertCube → X, Continuous f' ∧ Continuous g' ∧
          (∀ z : HilbertCube, dist (f z) (f' z) ≤ ε) ∧
          (∀ z : HilbertCube, dist (g z) (g' z) ≤ ε) ∧ Set.range f' ∩ Set.range g' = ∅ := by
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt]
  refine ⟨fun h ε hε f g hf hg ↦ ?_, fun h ε hε f g hf hg ↦ ?_⟩
  · obtain ⟨f', g', hf', hg', hdf, hdg, hdisj⟩ := h ε hε f g hf hg
    exact ⟨f', g', hf', hg', fun z ↦ (hdf z).le, fun z ↦ (hdg z).le,
      disjoint_iff_inter_eq_empty.mp hdisj⟩
  · obtain ⟨f', g', hf', hg', hdf, hdg, hdisj⟩ := h (ε / 2) (half_pos hε) f g hf hg
    exact ⟨f', g', hf', hg', fun z ↦ (hdf z).trans_lt (half_lt_self hε),
      fun z ↦ (hdg z).trans_lt (half_lt_self hε), disjoint_iff_inter_eq_empty.mpr hdisj⟩

private def prodBoolGluing {X : Type*} (f g : HilbertCube → X) (p : HilbertCube × Bool) : X :=
  Bool.casesOn p.2 (f p.1) (g p.1)

private lemma continuous_prodBoolGluing {X : Type*} [TopologicalSpace X] {f g : HilbertCube → X}
    (hf : Continuous f) (hg : Continuous g) : Continuous (prodBoolGluing f g) := by
  rw [continuous_iff_continuousAt]; rintro ⟨z, b⟩
  let gb : HilbertCube → X := Bool.casesOn b f g
  have hgb : Continuous gb := by cases b <;> assumption
  have hopen : IsOpen ((Set.univ : Set HilbertCube) ×ˢ ({b} : Set Bool)) :=
    isOpen_univ.prod (isOpen_discrete ({b} : Set Bool))
  refine ContinuousOn.continuousAt ((hgb.comp continuous_fst).continuousOn.congr ?_)
    (hopen.mem_nhds ⟨mem_univ z, rfl⟩)
  rintro ⟨w, bw⟩ ⟨-, rfl : bw = b⟩; cases bw <;> rfl

/-- Two-sheeted `HilbertCube × Bool` characterization of
`TopologicalSpace.HasTorunczykDisjointMapsProperty`: every continuous map
$F : Q \times \{0, 1\} \to X$ can be $\varepsilon$-approximated by a continuous map
$G : Q \times \{0, 1\} \to X$ with $G(Q \times \{0\}) \cap G(Q \times \{1\}) = \emptyset$. -/
theorem hasTorunczykDisjointMapsProperty_iff_prod_bool (X : Type*) [PseudoMetricSpace X] :
    HasTorunczykDisjointMapsProperty X ↔
      ∀ ε : ℝ, 0 < ε → ∀ F : HilbertCube × Bool → X, Continuous F →
        ∃ G : HilbertCube × Bool → X, Continuous G ∧
          (∀ p : HilbertCube × Bool, dist (F p) (G p) ≤ ε) ∧
          G '' (Set.univ ×ˢ {false}) ∩ G '' (Set.univ ×ˢ {true}) = ∅ := by
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_le]
  constructor
  · intro h ε hε F hF
    obtain ⟨f', g', hf', hg', hdf, hdg, hdisj⟩ :=
      h ε hε (fun z ↦ F (z, false)) (fun z ↦ F (z, true))
        (hF.comp (continuous_id.prodMk continuous_const))
        (hF.comp (continuous_id.prodMk continuous_const))
    refine ⟨prodBoolGluing f' g', continuous_prodBoolGluing hf' hg',
      fun ⟨z, b⟩ ↦ by cases b; exacts [hdf z, hdg z], ?_⟩
    have him0 : prodBoolGluing f' g' '' (Set.univ ×ˢ {false}) = Set.range f' := by
      ext x
      exact ⟨fun ⟨⟨z, b⟩, ⟨_, hb⟩, hz⟩ ↦
          ⟨z, by simp only [Set.mem_singleton_iff] at hb; subst hb; exact hz⟩,
        fun ⟨z, hz⟩ ↦ ⟨(z, false), ⟨mem_univ z, rfl⟩, hz⟩⟩
    have him1 : prodBoolGluing f' g' '' (Set.univ ×ˢ {true}) = Set.range g' := by
      ext x
      exact ⟨fun ⟨⟨z, b⟩, ⟨_, hb⟩, hz⟩ ↦
          ⟨z, by simp only [Set.mem_singleton_iff] at hb; subst hb; exact hz⟩,
        fun ⟨z, hz⟩ ↦ ⟨(z, true), ⟨mem_univ z, rfl⟩, hz⟩⟩
    rw [him0, him1, hdisj]
  · intro h ε hε f g hf hg
    obtain ⟨G, hG, hdG, hdisj⟩ := h ε hε (prodBoolGluing f g) (continuous_prodBoolGluing hf hg)
    let f' : HilbertCube → X := fun z ↦ G (z, false)
    let g' : HilbertCube → X := fun z ↦ G (z, true)
    refine ⟨f', g', hG.comp (continuous_id.prodMk continuous_const),
      hG.comp (continuous_id.prodMk continuous_const), fun z ↦ hdG (z, false),
      fun z ↦ hdG (z, true), ?_⟩
    have him0 : Set.range f' = G '' (Set.univ ×ˢ {false}) := by ext x; simp [f']
    have him1 : Set.range g' = G '' (Set.univ ×ˢ {true}) := by ext x; simp [g']
    rw [him0, him1, hdisj]

end Characterizations

section FinCubeAndFunctoriality

open scoped PiCountable

private def hilbertCubeProjFin (n : ℕ) (z : HilbertCube) : Fin n → Set.Icc (0 : ℝ) 1 :=
  fun i ↦ z i.val

private def hilbertCubeInclFin (n : ℕ) (v : Fin n → Set.Icc (0 : ℝ) 1) : HilbertCube :=
  fun k ↦ if hk : k < n then v ⟨k, hk⟩ else hilbertCubeZero k

private lemma hilbertCubeProjFin_apply (n : ℕ) (z : HilbertCube) (i : Fin n) :
    hilbertCubeProjFin n z i = z i.val := rfl

private lemma hilbertCubeInclFin_apply_lt {n k : ℕ} (hk : k < n)
    (v : Fin n → Set.Icc (0 : ℝ) 1) : hilbertCubeInclFin n v k = v ⟨k, hk⟩ := dite_eq_left hk

private lemma hilbertCubeInclFin_apply_not_lt {n k : ℕ} (hk : ¬ k < n)
    (v : Fin n → Set.Icc (0 : ℝ) 1) : hilbertCubeInclFin n v k = hilbertCubeZero k :=
  dite_eq_right hk

private lemma hilbertCubeProjFin_inclFin (n : ℕ) (v : Fin n → Set.Icc (0 : ℝ) 1) :
    hilbertCubeProjFin n (hilbertCubeInclFin n v) = v := by
  ext i; simp only [hilbertCubeProjFin_apply, hilbertCubeInclFin_apply_lt i.isLt]

private lemma continuous_hilbertCubeProjFin (n : ℕ) : Continuous (hilbertCubeProjFin n) :=
  continuous_pi fun i ↦ continuous_apply i.val

private lemma continuous_hilbertCubeInclFin (n : ℕ) : Continuous (hilbertCubeInclFin n) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k < n
  · rw [show (fun v ↦ hilbertCubeInclFin n v k) = fun v ↦ v ⟨k, hk⟩ from
      funext fun v ↦ hilbertCubeInclFin_apply_lt hk v]
    exact continuous_apply (⟨k, hk⟩ : Fin n)
  · rw [show (fun v ↦ hilbertCubeInclFin n v k) = fun _ ↦ hilbertCubeZero k from
      funext fun v ↦ hilbertCubeInclFin_apply_not_lt hk v]
    exact continuous_const

private lemma dist_hilbertCubeInclFin_proj_le (n : ℕ) (z : HilbertCube) :
    dist z (hilbertCubeInclFin n (hilbertCubeProjFin n z)) ≤ 2 * (1 / 2 : ℝ) ^ n := by
  let tail : ℕ → ℝ := fun k ↦ if k < n then 0 else (1 / 2 : ℝ) ^ k
  have hsum_shift : HasSum (fun m : ℕ ↦ tail (m + n)) (2 * (1 / 2 : ℝ) ^ n) := by
    have heq : (fun m : ℕ ↦ tail (m + n)) = fun m : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ m := by
      ext m; have hnot : ¬ (m + n < n) := by omega
      simp only [tail, hnot, ↓reduceIte, pow_add, mul_comm]
    rw [heq, mul_comm]; exact hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ n)
  have hsum_tail : HasSum tail (2 * (1 / 2 : ℝ) ^ n) := by
    refine (Function.Injective.hasSum_iff (add_left_injective n) fun k hk ↦ ?_).mp hsum_shift
    have hlt : k < n := by
      by_contra hge; exact hk ⟨k - n, Nat.sub_add_cancel (not_lt.mp hge)⟩
    exact ite_eq_left hlt
  rw [PiCountable.dist_eq_tsum, ← hsum_tail.tsum_eq]
  refine (PiCountable.dist_summable z _).tsum_le_tsum (fun k ↦ ?_) hsum_tail.summable
  by_cases hk : k < n
  · simp only [tail, hk, ↓reduceIte, hilbertCubeInclFin_apply_lt hk, hilbertCubeProjFin_apply,
      dist_self, min_eq_right (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ Encodable.encode k), le_rfl]
  · simp only [tail, hk, ↓reduceIte, Encodable.encode_nat, one_div]; exact min_le_left _ _

/-- Finite-cube domain characterization of `TopologicalSpace.HasTorunczykDisjointMapsProperty`: a
pseudo-metric space $X$ satisfies Toruńczyk's disjoint-maps property for maps from $Q$ if and only
if every pair of continuous maps $f, g : [0, 1]^n \to X$ ($n \in \mathbb{N}$) can be
$\varepsilon$-approximated by continuous maps with disjoint images. -/
theorem hasTorunczykDisjointMapsProperty_iff_forall_finCube (X : Type*) [PseudoMetricSpace X] :
    HasTorunczykDisjointMapsProperty X ↔
      ∀ (n : ℕ) (ε : ℝ), 0 < ε →
        ∀ f g : (Fin n → Set.Icc (0 : ℝ) 1) → X, Continuous f → Continuous g →
          ∃ f' g' : (Fin n → Set.Icc (0 : ℝ) 1) → X, Continuous f' ∧ Continuous g' ∧
            (∀ v : Fin n → Set.Icc (0 : ℝ) 1, dist (f v) (f' v) < ε) ∧
            (∀ v : Fin n → Set.Icc (0 : ℝ) 1, dist (g v) (g' v) < ε) ∧
            Disjoint (Set.range f') (Set.range g') := by
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt]
  constructor
  · intro h n ε hε f g hf hg
    obtain ⟨F', G', hF', hG', hdF, hdG, hdisj⟩ :=
      h ε hε (f ∘ hilbertCubeProjFin n) (g ∘ hilbertCubeProjFin n)
        (hf.comp (continuous_hilbertCubeProjFin n)) (hg.comp (continuous_hilbertCubeProjFin n))
    refine ⟨F' ∘ hilbertCubeInclFin n, G' ∘ hilbertCubeInclFin n,
      hF'.comp (continuous_hilbertCubeInclFin n), hG'.comp (continuous_hilbertCubeInclFin n),
      ?_, ?_, hdisj.mono (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _)⟩
    · intro v; simpa only [Function.comp_apply, hilbertCubeProjFin_inclFin] using
        hdF (hilbertCubeInclFin n v)
    · intro v; simpa only [Function.comp_apply, hilbertCubeProjFin_inclFin] using
        hdG (hilbertCubeInclFin n v)
  · intro h ε hε f g hf hg
    obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hgδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hg) (ε / 2) (half_pos hε)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos (lt_min hδ₁ hδ₂))
      (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨f₀, g₀, hf₀, hg₀, hdf₀, hdg₀, hdisj₀⟩ :=
      h n (ε / 2) (half_pos hε) (f ∘ hilbertCubeInclFin n) (g ∘ hilbertCubeInclFin n)
        (hf.comp (continuous_hilbertCubeInclFin n)) (hg.comp (continuous_hilbertCubeInclFin n))
    have hdz : ∀ z : HilbertCube,
        dist z (hilbertCubeInclFin n (hilbertCubeProjFin n z)) < min δ₁ δ₂ :=
      fun z ↦ (dist_hilbertCubeInclFin_proj_le n z).trans_lt (by linarith)
    refine ⟨f₀ ∘ hilbertCubeProjFin n, g₀ ∘ hilbertCubeProjFin n,
      hf₀.comp (continuous_hilbertCubeProjFin n), hg₀.comp (continuous_hilbertCubeProjFin n),
      fun z ↦ (dist_triangle _ (f (hilbertCubeInclFin n (hilbertCubeProjFin n z))) _).trans_lt
        ((add_lt_add (hfδ ((hdz z).trans_le (min_le_left _ _)))
          (hdf₀ (hilbertCubeProjFin n z))).trans_eq (add_halves ε)),
      fun z ↦ (dist_triangle _ (g (hilbertCubeInclFin n (hilbertCubeProjFin n z))) _).trans_lt
        ((add_lt_add (hgδ ((hdz z).trans_le (min_le_right _ _)))
          (hdg₀ (hilbertCubeProjFin n z))).trans_eq (add_halves ε)),
      hdisj₀.mono (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _)⟩

/-- Compact-homeomorphism invariance of `TopologicalSpace.HasTorunczykDisjointMapsProperty`: if $X$
is a compact pseudo-metric space satisfying `TopologicalSpace.HasTorunczykDisjointMapsProperty` and
$e : X \simeq_t Y$ is a homeomorphism onto a pseudo-metric space $Y$, then $Y$ satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem HasTorunczykDisjointMapsProperty.of_homeomorph {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    (e : X ≃ₜ Y) (hX : HasTorunczykDisjointMapsProperty X) :
    HasTorunczykDisjointMapsProperty Y := by
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt] at hX ⊢
  intro ε hε f g hf hg
  obtain ⟨δ, hδ, heδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) ε hε
  obtain ⟨f₀, g₀, hf₀, hg₀, hdf₀, hdg₀, hdisj₀⟩ :=
    hX δ hδ (e.symm ∘ f) (e.symm ∘ g) (e.symm.continuous.comp hf) (e.symm.continuous.comp hg)
  refine ⟨e ∘ f₀, e ∘ g₀, e.continuous.comp hf₀, e.continuous.comp hg₀,
    fun z ↦ by simpa only [Function.comp_apply, e.apply_symm_apply] using heδ (hdf₀ z),
    fun z ↦ by simpa only [Function.comp_apply, e.apply_symm_apply] using heδ (hdg₀ z), ?_⟩
  rw [Set.range_comp, Set.range_comp]; exact disjoint_image_of_injective e.injective hdisj₀

/-- For homeomorphic compact pseudo-metric spaces $X$ and $Y$,
`TopologicalSpace.HasTorunczykDisjointMapsProperty` holds for $X$ if and only if it holds for $Y$.
-/
theorem hasTorunczykDisjointMapsProperty_iff_of_homeomorph {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] (e : X ≃ₜ Y) :
    HasTorunczykDisjointMapsProperty X ↔ HasTorunczykDisjointMapsProperty Y := by
  have : CompactSpace Y := e.compactSpace
  exact ⟨HasTorunczykDisjointMapsProperty.of_homeomorph e,
    HasTorunczykDisjointMapsProperty.of_homeomorph e.symm⟩

/-- Left Cartesian product absorption: if $X$ satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`, then so does $X \times Y$ for every
pseudo-metric space $Y$. -/
theorem HasTorunczykDisjointMapsProperty.prod_left {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (hX : HasTorunczykDisjointMapsProperty X) :
    HasTorunczykDisjointMapsProperty (X × Y) := by
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt] at hX ⊢
  intro ε hε f g hf hg
  obtain ⟨f₁', g₁', hf₁', hg₁', hdf₁, hdg₁, hdisj⟩ :=
    hX ε hε (Prod.fst ∘ f) (Prod.fst ∘ g) (continuous_fst.comp hf) (continuous_fst.comp hg)
  have hdist : ∀ (p : X × Y) (x : X), dist p (x, p.2) = dist p.1 x := fun p x ↦ by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  refine ⟨fun z ↦ (f₁' z, (f z).2), fun z ↦ (g₁' z, (g z).2),
    hf₁'.prodMk (continuous_snd.comp hf), hg₁'.prodMk (continuous_snd.comp hg),
    fun z ↦ (hdist (f z) (f₁' z)).trans_lt (hdf₁ z),
    fun z ↦ (hdist (g z) (g₁' z)).trans_lt (hdg₁ z), ?_⟩
  rw [Set.disjoint_iff]; rintro ⟨x, y⟩ ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
  exact Set.disjoint_iff.mp hdisj ⟨⟨z₁, congrArg Prod.fst hz₁⟩, ⟨z₂, congrArg Prod.fst hz₂⟩⟩

/-- Right Cartesian product absorption: if $Y$ satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`, then so does $X \times Y$ for every
pseudo-metric space $X$. -/
theorem HasTorunczykDisjointMapsProperty.prod_right {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (hY : HasTorunczykDisjointMapsProperty Y) :
    HasTorunczykDisjointMapsProperty (X × Y) := by
  have hYX : HasTorunczykDisjointMapsProperty (Y × X) := hY.prod_left
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt] at hYX ⊢
  intro ε hε f g hf hg
  obtain ⟨f', g', hf', hg', hdf, hdg, hdisj⟩ :=
    hYX ε hε (Prod.swap ∘ f) (Prod.swap ∘ g) (continuous_swap.comp hf) (continuous_swap.comp hg)
  have hdist : ∀ (p : X × Y) (q : Y × X), dist p q.swap = dist p.swap q := fun p q ↦ by
    simp only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm]
  refine ⟨Prod.swap ∘ f', Prod.swap ∘ g', continuous_swap.comp hf', continuous_swap.comp hg',
    fun z ↦ (hdist (f z) (f' z)).trans_lt (hdf z),
    fun z ↦ (hdist (g z) (g' z)).trans_lt (hdg z), ?_⟩
  rw [Set.range_comp, Set.range_comp]
  exact Set.disjoint_image_of_injective Prod.swap_injective hdisj

end FinCubeAndFunctoriality

section Witnesses

open scoped PiCountable

universe u

/-- The Hilbert cube $Q = [0, 1]^{\mathbb{N}}$ (equipped with `PiCountable.pseudoMetricSpace`, whose
induced topology coincides definitionally with the product topology) satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem hasTorunczykDisjointMapsProperty_hilbertCube :
    HasTorunczykDisjointMapsProperty HilbertCube := by
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt]; intro ε hε f g hf hg
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  let c₀ : Set.Icc (0 : ℝ) 1 := hilbertCubeZero 0
  let c₁ : Set.Icc (0 : ℝ) 1 := hilbertCubeOne 0
  let f' : HilbertCube → HilbertCube := fun z ↦ Function.update (f z) N c₀
  let g' : HilbertCube → HilbertCube := fun z ↦ Function.update (g z) N c₁
  have hcont_upd : ∀ (h : HilbertCube → HilbertCube), Continuous h →
      ∀ c : Set.Icc (0 : ℝ) 1, Continuous (fun z ↦ Function.update (h z) N c) := by
    intro h hh c; refine continuous_pi fun i ↦ ?_
    by_cases hi : i = N
    · subst hi
      rw [show (fun z ↦ Function.update (h z) i c i) = fun _ ↦ c from
        funext fun z ↦ Function.update_self i c (h z)]
      exact continuous_const
    · rw [show (fun z ↦ Function.update (h z) N c i) = (fun p : HilbertCube ↦ p i) ∘ h from
        funext fun z ↦ Function.update_of_ne hi c (h z)]
      exact (continuous_apply i).comp hh
  have hdist_upd : ∀ (x : HilbertCube) (c : Set.Icc (0 : ℝ) 1),
      dist x (Function.update x N c) ≤ (2⁻¹ : ℝ) ^ N := fun x c ↦ by
    rw [PiCountable.dist_eq_tsum, tsum_eq_single N]
    · simpa only [Encodable.encode_nat] using min_le_left ((2⁻¹ : ℝ) ^ N) _
    · intro i hi
      simp only [Function.update_of_ne hi, dist_self,
        min_eq_right (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ Encodable.encode i)]
  refine ⟨f', g', hcont_upd f hf c₀, hcont_upd g hg c₁,
    fun z ↦ (hdist_upd (f z) c₀).trans_lt hN, fun z ↦ (hdist_upd (g z) c₁).trans_lt hN, ?_⟩
  rw [Set.disjoint_iff]; rintro x ⟨⟨z₁, rfl⟩, ⟨z₂, h₂⟩⟩
  have hcoord : (g' z₂ N : ℝ) = (f' z₁ N : ℝ) := congrArg (fun w : HilbertCube ↦ (w N : ℝ)) h₂
  simp only [g', f', Function.update_self, c₀, c₁, coe_hilbertCubeZero_apply,
    coe_hilbertCubeOne_apply] at hcoord
  exact one_ne_zero hcoord

/-- Every pseudo-metric space $X$ homeomorphic to `TopologicalSpace.HilbertCube` satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem hasTorunczykDisjointMapsProperty_of_homeomorph_hilbertCube {X : Type*}
    [PseudoMetricSpace X] (e : X ≃ₜ HilbertCube) :
    HasTorunczykDisjointMapsProperty X :=
  HasTorunczykDisjointMapsProperty.of_homeomorph e.symm hasTorunczykDisjointMapsProperty_hilbertCube

/-- Every pseudo-metric space in an arbitrary universe homeomorphic to
`TopologicalSpace.HilbertCube` satisfies `TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem hasTorunczykDisjointMapsProperty_of_nonempty_homeomorph_hilbertCube {X : Type u}
    [PseudoMetricSpace X] (h : Nonempty (X ≃ₜ HilbertCube)) :
    HasTorunczykDisjointMapsProperty X :=
  let ⟨e⟩ := h; hasTorunczykDisjointMapsProperty_of_homeomorph_hilbertCube e

/-- The compact unit interval $[0, 1] \subseteq \mathbb{R}$ does not satisfy
`TopologicalSpace.HasTorunczykDisjointMapsProperty`, by connectedness of
`TopologicalSpace.HilbertCube` and the intermediate value property. -/
theorem not_hasTorunczykDisjointMapsProperty_unitInterval :
    ¬ HasTorunczykDisjointMapsProperty (Set.Icc (0 : ℝ) 1) := by
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt]; intro h
  obtain ⟨f', g', hf', -, hdf, hdg, hdisj⟩ :=
    h (1 / 4) (by norm_num) (fun z ↦ z 0) (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
      (continuous_apply 0) continuous_const
  have hd0 : |(0 : ℝ) - (f' hilbertCubeZero : ℝ)| < 1 / 4 := by
    have h0 := hdf hilbertCubeZero
    rwa [Subtype.dist_eq, Real.dist_eq, coe_hilbertCubeZero_apply] at h0
  have hd1 : |(1 : ℝ) - (f' hilbertCubeOne : ℝ)| < 1 / 4 := by
    have h1 := hdf hilbertCubeOne
    rwa [Subtype.dist_eq, Real.dist_eq, coe_hilbertCubeOne_apply] at h1
  have hdg0 : |(1 / 2 : ℝ) - (g' hilbertCubeZero : ℝ)| < 1 / 4 := by
    have hg0 := hdg hilbertCubeZero; rwa [Subtype.dist_eq, Real.dist_eq] at hg0
  have hf'0 : (f' hilbertCubeZero : ℝ) < 1 / 4 := by linarith [(abs_lt.mp hd0).1]
  have hf'1 : 3 / 4 < (f' hilbertCubeOne : ℝ) := by linarith [(abs_lt.mp hd1).2]
  have hg'0_lo : 1 / 4 < (g' hilbertCubeZero : ℝ) := by linarith [(abs_lt.mp hdg0).2]
  have hg'0_hi : (g' hilbertCubeZero : ℝ) < 3 / 4 := by linarith [(abs_lt.mp hdg0).1]
  have hconn : IsPreconnected (Set.range fun z : HilbertCube ↦ (f' z : ℝ)) :=
    isPreconnected_range (continuous_subtypeVal.comp hf')
  obtain ⟨z, hz⟩ := hconn.Icc_subset ⟨hilbertCubeZero, rfl⟩ ⟨hilbertCubeOne, rfl⟩
    ⟨(hf'0.trans hg'0_lo).le, (hg'0_hi.trans hf'1).le⟩
  exact Set.disjoint_iff.mp hdisj ⟨⟨z, rfl⟩, ⟨hilbertCubeZero, (Subtype.ext hz).symm⟩⟩

/-- The compact unit interval $[0, 1]$ is not homeomorphic to `TopologicalSpace.HilbertCube`. -/
theorem not_nonempty_unitInterval_homeomorph_hilbertCube :
    ¬ Nonempty (Set.Icc (0 : ℝ) 1 ≃ₜ HilbertCube) :=
  fun h ↦ not_hasTorunczykDisjointMapsProperty_unitInterval
    (hasTorunczykDisjointMapsProperty_of_nonempty_homeomorph_hilbertCube h)

/-- Non-vacuity positive witness: `TopologicalSpace.HilbertCube` (with `PiCountable.metricSpace`) is
a nontrivial compact metric space satisfying `TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem exists_nontrivial_hasTorunczykDisjointMapsProperty :
    ∃ (X : Type) (mX : MetricSpace X),
      @CompactSpace X mX.toUniformSpace.toTopologicalSpace ∧ Nontrivial X ∧
        @HasTorunczykDisjointMapsProperty X mX.toPseudoMetricSpace :=
  ⟨HilbertCube, PiCountable.metricSpace, inferInstance, nontrivial_hilbertCube,
    hasTorunczykDisjointMapsProperty_hilbertCube⟩

/-- Non-tautology negative witness: the compact unit interval $[0, 1] \subseteq \mathbb{R}$ is a
nontrivial compact metric space failing `TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem exists_nontrivial_not_hasTorunczykDisjointMapsProperty :
    ∃ (X : Type) (mX : MetricSpace X),
      @CompactSpace X mX.toUniformSpace.toTopologicalSpace ∧ Nontrivial X ∧
        ¬ @HasTorunczykDisjointMapsProperty X mX.toPseudoMetricSpace :=
  ⟨Set.Icc (0 : ℝ) 1, inferInstance, isCompact_iff_compactSpace.mp isCompact_Icc,
    inferInstance, not_hasTorunczykDisjointMapsProperty_unitInterval⟩

end Witnesses

end TopologicalSpace
