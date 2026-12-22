module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Convex.Function

/-!
# Gerstewitz (Tammer) Nonlinear Scalarizing Functional

This module develops the Gerstewitz (Tammer) scalarizing functional `ProperCone.gerstewitz`
associated with a proper convex cone `K : ProperCone ℝ E` and an interior direction
`e ∈ interior (K : Set E)`:

$$\varphi_{K, e}(x) := \inf \{t \in \mathbb{R} \mid t e - x \in K\}.$$

1. **Salience and non-totality**: `ProperCone.ne_top_of_isSalient` shows that every salient
   proper cone in a nontrivial topological module differs from `⊤`.
2. **Gerstewitz translation set and functional**: `ProperCone.gerstewitzSet` and
   `ProperCone.gerstewitz`, with `gerstewitzSet_def`, `mem_gerstewitzSet_iff`,
   `mem_gerstewitzSet_iff_mem_sub` (equivalence with `x ∈ {t • e} - (K : Set E)`), and
   `gerstewitz_def`.
3. **Sublevel characterizations, sublinearity, monotonicity, and Lipschitz continuity**: under
   `K ≠ ⊤` and `e ∈ interior (K : Set E)` in a real normed space, `-e ∉ K`, nonemptiness,
   closedness, and lower boundedness of `K.gerstewitzSet e x`, exact sublevel and strict-sublevel
   characterizations (`gerstewitz_le_iff`, `sublevel_gerstewitz_eq`, `gerstewitz_lt_iff`,
   `strictSublevel_gerstewitz_eq`), translation property (`gerstewitz_add_smul`), normalization
   (`gerstewitz_zero`), positive homogeneity (`gerstewitz_smul_of_nonneg`), subadditivity
   (`gerstewitz_add_le`), convexity (`convexOn_gerstewitz`), `K`-monotonicity (`gerstewitz_mono`),
   strict `(interior K)`-monotonicity (`gerstewitz_strictMono_interior`), Lipschitz continuity
   (`lipschitzWith_gerstewitz`), and continuity (`continuous_gerstewitz`).
4. **Concrete witnesses**: closed-form Chebyshev evaluation on `ProperCone.nonnegOrthant (Fin 2)`
   along `!₂[(1 : ℝ), 1]`, joint non-vacuity of `K ≠ ⊤` and `e ∈ interior (K : Set E)` on
   `ProperCone.nonnegOrthant (Fin 2)`, and `gerstewitzSet_top_eq_univ` witnessing sharpness of
   `K ≠ ⊤`.

## Main declarations

- `ProperCone.ne_top_of_isSalient`, `ProperCone.gerstewitzSet`, `ProperCone.gerstewitzSet_def`,
  `ProperCone.mem_gerstewitzSet_iff`, `ProperCone.mem_gerstewitzSet_iff_mem_sub`,
  `ProperCone.gerstewitz`, `ProperCone.gerstewitz_def`, `ProperCone.isClosed_gerstewitzSet`.
- `ProperCone.neg_notMem_of_mem_interior`, `ProperCone.nonempty_gerstewitzSet`,
  `ProperCone.bddBelow_gerstewitzSet`, `ProperCone.gerstewitz_le_iff`,
  `ProperCone.sublevel_gerstewitz_eq`, `ProperCone.gerstewitz_lt_iff`,
  `ProperCone.strictSublevel_gerstewitz_eq`.
- `ProperCone.gerstewitz_add_smul`, `ProperCone.gerstewitz_zero`,
  `ProperCone.gerstewitz_smul_of_nonneg`, `ProperCone.gerstewitz_add_le`,
  `ProperCone.convexOn_gerstewitz`, `ProperCone.gerstewitz_mono`,
  `ProperCone.gerstewitz_strictMono_interior`, `ProperCone.lipschitzWith_gerstewitz`,
  `ProperCone.continuous_gerstewitz`.
- `ProperCone.gerstewitz_nonnegOrthant_finTwo`,
  `ProperCone.nonnegOrthant_finTwo_ne_top_and_mem_interior`,
  `ProperCone.gerstewitzSet_top_eq_univ`, `ProperCone.not_bddBelow_gerstewitzSet_top`.

## References

* Marius Durea, Elena-Andreea Florea, *Conic cancellation laws and some applications*,
  arXiv:2307.07185 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise NNReal

namespace ProperCone

/-! ### Salience and non-totality -/

section SalientNeTop
variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E]

/-- Every salient proper cone in a nontrivial topological module is strictly smaller than the
total cone `⊤`. -/
theorem ne_top_of_isSalient [Nontrivial E] {K : ProperCone R E} (hK : K.IsSalient) : K ≠ ⊤ :=
  fun h ↦ not_isSalient_top (R := R) (E := E) (h ▸ hK)

end SalientNeTop

/-! ### Gerstewitz translation set and scalarizing functional -/

section SubMem
variable {E : Type*} [AddCommGroup E]

private lemma mem_singleton_sub_iff {a x : E} {S : Set E} :
    x ∈ ({a} - S) ↔ a - x ∈ S := by
  rw [Set.mem_sub]
  refine ⟨?_, fun h ↦ ⟨a, rfl, a - x, h, sub_sub_cancel a x⟩⟩
  rintro ⟨_, rfl, k, hk, rfl⟩
  rw [sub_sub_cancel]
  exact hk

end SubMem

section Defs
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- The Gerstewitz translation set `{t : ℝ | t • e - x ∈ (K : Set E)}` of scalars `t` for which
`x ∈ {t • e} - (K : Set E)`. -/
def gerstewitzSet (K : ProperCone ℝ E) (e x : E) : Set ℝ :=
  {t : ℝ | t • e - x ∈ (K : Set E)}

/-- Definitional equality for `ProperCone.gerstewitzSet`. -/
lemma gerstewitzSet_def (K : ProperCone ℝ E) (e x : E) :
    K.gerstewitzSet e x = {t : ℝ | t • e - x ∈ (K : Set E)} := rfl

/-- Membership in `K.gerstewitzSet e x` means `t • e - x ∈ K`. -/
@[simp, grind =] lemma mem_gerstewitzSet_iff {K : ProperCone ℝ E} {e x : E} {t : ℝ} :
    t ∈ K.gerstewitzSet e x ↔ t • e - x ∈ K := .rfl

/-- Equivalence between `t ∈ K.gerstewitzSet e x` and `x ∈ {t • e} - (K : Set E)`. -/
theorem mem_gerstewitzSet_iff_mem_sub {K : ProperCone ℝ E} {e x : E} {t : ℝ} :
    t ∈ K.gerstewitzSet e x ↔ x ∈ ({t • e} - (K : Set E)) := by
  rw [mem_gerstewitzSet_iff, ← SetLike.mem_coe, mem_singleton_sub_iff]

/-- The Gerstewitz (Tammer) scalarizing functional `sInf (K.gerstewitzSet e x)` associated with a
proper cone `K` and direction `e : E`. -/
noncomputable def gerstewitz (K : ProperCone ℝ E) (e x : E) : ℝ :=
  sInf (K.gerstewitzSet e x)

/-- Definitional formula for `ProperCone.gerstewitz`. -/
lemma gerstewitz_def (K : ProperCone ℝ E) (e x : E) :
    K.gerstewitz e x = sInf (K.gerstewitzSet e x) := rfl

/-- For every `e` and `x`, the Gerstewitz translation set `K.gerstewitzSet e x` is closed in `ℝ`. -/
theorem isClosed_gerstewitzSet [ContinuousSub E] [ContinuousSMul ℝ E]
    (K : ProperCone ℝ E) (e x : E) : IsClosed (K.gerstewitzSet e x) :=
  K.isClosed.preimage ((continuous_id.smul continuous_const).sub continuous_const)

end Defs

/-! ### Sublevel sets, sublinearity, monotonicity, and Lipschitz continuity -/

section NormedProperties
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_ball_mem_cone_of_div_lt {K : ProperCone ℝ E} {e : E}
    (he : e ∈ interior (K : Set E)) :
    ∃ r > 0, ∀ (z : E) (t : ℝ), ‖z‖ / r < t → t • e - z ∈ K := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  refine ⟨r, hr, fun z t ht ↦ ?_⟩
  have h0 : 0 ≤ ‖z‖ / r := div_nonneg (norm_nonneg z) hr.le
  have htpos : 0 < t := h0.trans_lt ht
  have hmem : e - t⁻¹ • z ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr htpos.le), inv_mul_lt_iff₀ htpos]
    rwa [div_lt_iff₀ hr] at ht)
  have hscaled := K.smul_mem hmem htpos.le
  rwa [smul_sub, smul_inv_smul₀ htpos.ne'] at hscaled

private lemma smul_mem_interior_of_pos {K : ProperCone ℝ E} {u : E}
    (hu : u ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c) :
    c • u ∈ interior (K : Set E) := by
  have hsub : c • (K : Set E) ⊆ (K : Set E) := by
    rintro _ ⟨y, hy, rfl⟩
    exact K.smul_mem hy hc.le
  exact interior_mono hsub (by rw [interior_smul₀ hc.ne']; exact Set.smul_mem_smul_set hu)

private lemma add_mem_interior_of_mem_interior_of_mem {K : ProperCone ℝ E} {u v : E}
    (hu : u ∈ interior (K : Set E)) (hv : v ∈ K) :
    u + v ∈ interior (K : Set E) := by
  have hsub : (K : Set E) + (K : Set E) ⊆ (K : Set E) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact K.add_mem ha hb
  exact interior_mono hsub (subset_interior_add_left (Set.add_mem_add hu hv))

/-- Whenever `e ∈ interior (K : Set E)`, the Gerstewitz translation set `K.gerstewitzSet e x` is
nonempty for every `x : E`. -/
theorem nonempty_gerstewitzSet {K : ProperCone ℝ E} {e : E}
    (he : e ∈ interior (K : Set E)) (x : E) : (K.gerstewitzSet e x).Nonempty := by
  obtain ⟨r, _, hcone⟩ := exists_ball_mem_cone_of_div_lt he
  exact ⟨‖x‖ / r + 1, hcone x (‖x‖ / r + 1) (lt_add_one _)⟩

/-- If `K ≠ ⊤` and `e ∈ interior (K : Set E)`, then `-e ∉ K`. -/
theorem neg_notMem_of_mem_interior {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) : -e ∉ K := by
  intro hneg
  obtain ⟨r, hr, hcone⟩ := exists_ball_mem_cone_of_div_lt he
  apply hK
  ext z
  simp only [ClosedSubmodule.mem_top, iff_true]
  let t : ℝ := ‖-z‖ / r + 1
  have ht : 0 ≤ t := by positivity
  have h1 : t • e - (-z) ∈ K := hcone (-z) t (lt_add_one _)
  have h2 : t • (-e) ∈ K := K.smul_mem hneg ht
  have hsum := K.add_mem h1 h2
  rwa [show (t • e - (-z)) + t • (-e) = z by module] at hsum

/-- If `K ≠ ⊤` and `e ∈ interior (K : Set E)`, then `K.gerstewitzSet e x` is bounded below for
every `x : E`. -/
theorem bddBelow_gerstewitzSet {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) (x : E) : BddBelow (K.gerstewitzSet e x) := by
  obtain ⟨r, _, hcone⟩ := exists_ball_mem_cone_of_div_lt he
  let s : ℝ := ‖-x‖ / r + 1
  have hs : s • e + x ∈ K := by
    simpa only [sub_neg_eq_add] using hcone (-x) s (lt_add_one _)
  refine ⟨-s, fun t ht ↦ ?_⟩
  by_contra! hlt
  have hsum : (t + s) • e ∈ K := by
    have hmem := K.add_mem ht hs
    rwa [show (t • e - x) + (s • e + x) = (t + s) • e by module] at hmem
  have hpos : 0 < -(t + s) := by linarith
  have hneg : -e ∈ K := by
    have hscaled := K.smul_mem hsum (inv_nonneg.mpr hpos.le)
    rwa [smul_smul, inv_mul_eq_div, div_neg, div_self (by linarith : t + s ≠ 0),
      neg_one_smul] at hscaled
  exact neg_notMem_of_mem_interior hK he hneg

/-- Sublevel membership characterization for `ProperCone.gerstewitz`: when `K ≠ ⊤` and
`e ∈ interior (K : Set E)`, `K.gerstewitz e x ≤ r` if and only if `r • e - x ∈ K`. -/
theorem gerstewitz_le_iff {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) {x : E} {r : ℝ} :
    K.gerstewitz e x ≤ r ↔ r • e - x ∈ K := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ csInf_le (bddBelow_gerstewitzSet hK he x) hmem⟩
  have hmin : K.gerstewitz e x ∈ K.gerstewitzSet e x :=
    (isClosed_gerstewitzSet K e x).csInf_mem (nonempty_gerstewitzSet he x)
      (bddBelow_gerstewitzSet hK he x)
  have hdiff : (r - K.gerstewitz e x) • e ∈ K :=
    K.smul_mem (interior_subset he) (sub_nonneg.mpr hle)
  have hsum := K.add_mem hmin hdiff
  rwa [show (K.gerstewitz e x • e - x) + (r - K.gerstewitz e x) • e = r • e - x by module] at hsum

/-- Sublevel sets of `ProperCone.gerstewitz`: `{u : E | K.gerstewitz e u ≤ r} = {r • e} - K`. -/
theorem sublevel_gerstewitz_eq {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) (r : ℝ) :
    {u : E | K.gerstewitz e u ≤ r} = {r • e} - (K : Set E) := by
  ext u
  rw [Set.mem_ofPred_eq, gerstewitz_le_iff hK he, ← mem_gerstewitzSet_iff,
    mem_gerstewitzSet_iff_mem_sub]

/-- Strict sublevel membership characterization for `ProperCone.gerstewitz`: when `K ≠ ⊤` and
`e ∈ interior (K : Set E)`, `K.gerstewitz e x < r` if and only if
`r • e - x ∈ interior (K : Set E)`. -/
theorem gerstewitz_lt_iff {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) {x : E} {r : ℝ} :
    K.gerstewitz e x < r ↔ r • e - x ∈ interior (K : Set E) := by
  refine ⟨fun hlt ↦ ?_, fun hint ↦ ?_⟩
  · obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (nonempty_gerstewitzSet he x) hlt
    have h1 : (r - t) • e ∈ interior (K : Set E) := smul_mem_interior_of_pos he (sub_pos.mpr htr)
    have hsum := add_mem_interior_of_mem_interior_of_mem h1 ht
    rwa [show (r - t) • e + (t • e - x) = r • e - x by module] at hsum
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let ε : ℝ := δ / (‖e‖ + 1)
    have hε : 0 < ε := by positivity
    have hmem : (r - ε) • e - x ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm,
        show ((r - ε) • e - x) - (r • e - x) = -(ε • e) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
      have hmul : ε * ‖e‖ < ε * (‖e‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
      have heq : ε * (‖e‖ + 1) = δ := by dsimp [ε]; field_simp
      linarith)
    exact (csInf_le (bddBelow_gerstewitzSet hK he x) hmem).trans_lt (sub_lt_self r hε)

/-- Strict sublevel sets of `ProperCone.gerstewitz`:
`{u : E | K.gerstewitz e u < r} = {r • e} - interior (K : Set E)`. -/
theorem strictSublevel_gerstewitz_eq {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) (r : ℝ) :
    {u : E | K.gerstewitz e u < r} = {r • e} - interior (K : Set E) := by
  ext u
  rw [Set.mem_ofPred_eq, gerstewitz_lt_iff hK he, mem_singleton_sub_iff]

/-- Translation along the reference direction `e`:
`K.gerstewitz e (x + r • e) = K.gerstewitz e x + r`. -/
theorem gerstewitz_add_smul {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) (x : E) (r : ℝ) :
    K.gerstewitz e (x + r • e) = K.gerstewitz e x + r := by
  refine le_antisymm ?_ ?_
  · refine (gerstewitz_le_iff hK he).mpr ?_
    have h := (gerstewitz_le_iff hK he).mp (le_rfl : K.gerstewitz e x ≤ K.gerstewitz e x)
    rwa [show (K.gerstewitz e x + r) • e - (x + r • e) = K.gerstewitz e x • e - x by module]
  · refine le_sub_iff_add_le.mp <| (gerstewitz_le_iff hK he).mpr ?_
    have h := (gerstewitz_le_iff hK he).mp
      (le_rfl : K.gerstewitz e (x + r • e) ≤ K.gerstewitz e (x + r • e))
    rwa [show (K.gerstewitz e (x + r • e) - r) • e - x =
      K.gerstewitz e (x + r • e) • e - (x + r • e) by module]

/-- Normalization at the origin: `K.gerstewitz e 0 = 0` when `K ≠ ⊤` and
`e ∈ interior (K : Set E)`. -/
theorem gerstewitz_zero {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) : K.gerstewitz e 0 = 0 := by
  refine le_antisymm ((gerstewitz_le_iff hK he).mpr (by simp))
    (le_csInf (nonempty_gerstewitzSet he 0) fun t ht ↦ ?_)
  by_contra! hlt
  have hneg : -e ∈ K := by
    have hmem := K.smul_mem ht (inv_nonneg.mpr (neg_pos.mpr hlt).le)
    rwa [sub_zero, smul_smul, inv_mul_eq_div, div_neg, div_self hlt.ne, neg_one_smul] at hmem
  exact neg_notMem_of_mem_interior hK he hneg

/-- Positive homogeneity of `ProperCone.gerstewitz`: for `0 ≤ c`,
`K.gerstewitz e (c • x) = c * K.gerstewitz e x`. -/
theorem gerstewitz_smul_of_nonneg {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    K.gerstewitz e (c • x) = c * K.gerstewitz e x := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [gerstewitz_zero hK he]
  · refine le_antisymm ((gerstewitz_le_iff hK he).mpr ?_) ?_
    · have h := K.smul_mem ((gerstewitz_le_iff hK he).mp (le_rfl : K.gerstewitz e x ≤ _)) hcpos.le
      rwa [smul_sub, smul_smul] at h
    · refine (le_div_iff₀' hcpos).mp ?_
      rw [div_eq_inv_mul, gerstewitz_le_iff hK he]
      have h := K.smul_mem
        ((gerstewitz_le_iff hK he).mp (le_rfl : K.gerstewitz e (c • x) ≤ _))
        (inv_nonneg.mpr hcpos.le)
      rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul] at h

/-- Subadditivity of `ProperCone.gerstewitz`:
`K.gerstewitz e (x + y) ≤ K.gerstewitz e x + K.gerstewitz e y`. -/
theorem gerstewitz_add_le {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) (x y : E) :
    K.gerstewitz e (x + y) ≤ K.gerstewitz e x + K.gerstewitz e y := by
  refine (gerstewitz_le_iff hK he).mpr ?_
  have hx := (gerstewitz_le_iff hK he).mp (le_rfl : K.gerstewitz e x ≤ K.gerstewitz e x)
  have hy := (gerstewitz_le_iff hK he).mp (le_rfl : K.gerstewitz e y ≤ K.gerstewitz e y)
  have hsum := K.add_mem hx hy
  rwa [show (K.gerstewitz e x • e - x) + (K.gerstewitz e y • e - y) =
    (K.gerstewitz e x + K.gerstewitz e y) • e - (x + y) by module] at hsum

/-- Convexity of `ProperCone.gerstewitz e` on `Set.univ`. -/
theorem convexOn_gerstewitz {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) :
    ConvexOn ℝ Set.univ (K.gerstewitz e) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    K.gerstewitz e (a • x + b • y)
      ≤ K.gerstewitz e (a • x) + K.gerstewitz e (b • y) := gerstewitz_add_le hK he _ _
    _ = a * K.gerstewitz e x + b * K.gerstewitz e y := by
        rw [gerstewitz_smul_of_nonneg hK he ha, gerstewitz_smul_of_nonneg hK he hb]

/-- `K`-monotonicity of `ProperCone.gerstewitz`: if `y - x ∈ K`, then
`K.gerstewitz e x ≤ K.gerstewitz e y`. -/
theorem gerstewitz_mono {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) {x y : E} (hyx : y - x ∈ K) :
    K.gerstewitz e x ≤ K.gerstewitz e y := by
  refine (gerstewitz_le_iff hK he).mpr ?_
  have hy := (gerstewitz_le_iff hK he).mp (le_rfl : K.gerstewitz e y ≤ K.gerstewitz e y)
  have hsum := K.add_mem hy hyx
  rwa [show (K.gerstewitz e y • e - y) + (y - x) = K.gerstewitz e y • e - x by module] at hsum

/-- Strict `(interior K)`-monotonicity of `ProperCone.gerstewitz`: if
`y - x ∈ interior (K : Set E)`, then `K.gerstewitz e x < K.gerstewitz e y`. -/
theorem gerstewitz_strictMono_interior {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) {x y : E} (hyx : y - x ∈ interior (K : Set E)) :
    K.gerstewitz e x < K.gerstewitz e y := by
  refine (gerstewitz_lt_iff hK he).mpr ?_
  have hy := (gerstewitz_le_iff hK he).mp (le_rfl : K.gerstewitz e y ≤ K.gerstewitz e y)
  have hsum := add_mem_interior_of_mem_interior_of_mem hyx hy
  rwa [show (y - x) + (K.gerstewitz e y • e - y) = K.gerstewitz e y • e - x by module] at hsum

/-- Global Lipschitz continuity of `ProperCone.gerstewitz e` with a strictly positive Lipschitz
constant `L : ℝ≥0`. -/
theorem lipschitzWith_gerstewitz {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) :
    ∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L (K.gerstewitz e) := by
  obtain ⟨r, hr, hcone⟩ := exists_ball_mem_cone_of_div_lt he
  let L : ℝ≥0 := ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
  refine ⟨L, inv_pos.mpr hr, LipschitzWith.of_le_add_mul L fun x y ↦ ?_⟩
  have hbound : K.gerstewitz e (x - y) ≤ (L : ℝ) * ‖x - y‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : ‖x - y‖ / r < (L : ℝ) * ‖x - y‖ + ε := by
      change ‖x - y‖ / r < r⁻¹ * ‖x - y‖ + ε
      rw [div_eq_inv_mul]
      exact lt_add_of_pos_right _ hε
    exact (gerstewitz_le_iff hK he).mpr (hcone (x - y) _ hlt)
  calc
    K.gerstewitz e x = K.gerstewitz e (y + (x - y)) := by rw [add_sub_cancel]
    _ ≤ K.gerstewitz e y + K.gerstewitz e (x - y) := gerstewitz_add_le hK he y (x - y)
    _ ≤ K.gerstewitz e y + (L : ℝ) * dist x y := by
        rw [dist_eq_norm]
        exact add_le_add le_rfl hbound

/-- Global continuity of `ProperCone.gerstewitz e` when `K ≠ ⊤` and `e ∈ interior (K : Set E)`. -/
theorem continuous_gerstewitz {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) : Continuous (K.gerstewitz e) :=
  let ⟨_, _, h⟩ := lipschitzWith_gerstewitz hK he
  h.continuous

end NormedProperties

/-! ### Concrete witnesses -/

section Witnesses

/-- Closed-form evaluation on the planar nonnegative orthant along `e = !₂[(1 : ℝ), 1]`:
`(nonnegOrthant (Fin 2)).gerstewitz !₂[(1 : ℝ), 1] x = max (x.ofLp 0) (x.ofLp 1)`. -/
theorem gerstewitz_nonnegOrthant_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    (nonnegOrthant (Fin 2)).gerstewitz !₂[(1 : ℝ), 1] x = max (x.ofLp 0) (x.ofLp 1) := by
  have hset : (nonnegOrthant (Fin 2)).gerstewitzSet !₂[(1 : ℝ), 1] x =
      Set.Ici (max (x.ofLp 0) (x.ofLp 1)) := by
    ext t
    rw [mem_gerstewitzSet_iff, mem_nonnegOrthant_iff, Fin.forall_fin_two, Set.mem_Ici,
      max_le_iff]
    simp [sub_nonneg]
  rw [gerstewitz_def, hset, csInf_Ici]

/-- Joint non-vacuity witness for the hypotheses `K ≠ ⊤` and `e ∈ interior (K : Set E)` on the
planar nonnegative orthant `ProperCone.nonnegOrthant (Fin 2)` and `e = !₂[(1 : ℝ), 1]`. -/
theorem nonnegOrthant_finTwo_ne_top_and_mem_interior :
    nonnegOrthant (Fin 2) ≠ ⊤ ∧
      (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
        interior (nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨ne_top_of_isSalient (isRegular_nonnegOrthant (Fin 2)).isSalient, ?_⟩
  rw [mem_interior_nonnegOrthant_iff]
  intro i
  fin_cases i <;> norm_num

/-- Sharpness witness for `K ≠ ⊤`: at `K = (⊤ : ProperCone ℝ ℝ)` and `e = 1`, the Gerstewitz
translation set is the entire real line `Set.univ`. -/
theorem gerstewitzSet_top_eq_univ (x : ℝ) :
    (⊤ : ProperCone ℝ ℝ).gerstewitzSet 1 x = Set.univ := by
  ext t
  simp

/-- At `K = (⊤ : ProperCone ℝ ℝ)` and `e = 1`, the Gerstewitz translation set fails to be bounded
below, witnessing sharpness of `K ≠ ⊤` in `ProperCone.bddBelow_gerstewitzSet`. -/
theorem not_bddBelow_gerstewitzSet_top (x : ℝ) :
    ¬ BddBelow ((⊤ : ProperCone ℝ ℝ).gerstewitzSet 1 x) := by
  rw [gerstewitzSet_top_eq_univ]
  exact not_bddBelow_univ

end Witnesses

end ProperCone
