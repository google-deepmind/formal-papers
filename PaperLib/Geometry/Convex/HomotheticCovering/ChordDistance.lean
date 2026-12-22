module

public import PaperLib.Geometry.Convex.HomotheticCovering.Basic
public import PaperLib.Geometry.Convex.Illumination

/-!
# Interior Covering Numbers, Parallel-Chord Distances, and Hadwiger's Covering Conjecture

The `ℕ`-valued Levi--Hadwiger interior covering number $c(K)$, its Boltyanski--Martini--Soltan
equivalence $c(K) \le m \iff \gamma_m(K) < 1$ and dimension lower bound $c(K) \ge \dim E + 1$,
maximal parallel-chord lengths and relative Minkowski chord distances $d_K(p, q)$, affine
parallelepipeds in $\mathbb{R}^d$ with $c(P) = 2^d$, and Hadwiger's covering conjecture with its
illumination bridge and base cases $d = 0, 1$.

## Main declarations

- **Interior covering number & Boltyanski--Martini--Soltan equivalence**:
  `Convex.interiorCoveringNumber`, `Convex.coveringNumberBy_interior_lt_top`,
  `Convex.coe_interiorCoveringNumber`, `Convex.interiorCoveringNumber_le_iff`,
  `Convex.interiorCoveringNumber_pos`, `Convex.interiorCoveringNumber_image_affineEquiv`,
  `Convex.coveringNumberBy_interior_le_iff_coveringFunctional_lt_one`,
  `Convex.interiorCoveringNumber_le_iff_coveringFunctional_lt_one`,
  `Convex.finrank_add_one_le_interiorCoveringNumber`.
- **Parallel-chord Minkowski distance**: `Convex.maxParallelChordLength`,
  `Convex.minkowskiChordDist`, `Convex.half_minkowskiChordDist_le_of_mem_homotheticTranslate`,
  `Convex.half_minkowskiChordDist_le_of_segment_subset`,
  `Convex.minkowskiChordDist_closedBall_zero_one`, `Convex.minkowskiChordDist_closedBall_eq_dist`.
- **Parallelepipeds & Hadwiger's covering conjecture**: `Convex.IsParallelepiped`,
  `Convex.isParallelepiped_iff_exists_Icc_zero_one`,
  `Convex.coveringNumberBy_interior_eq_two_pow_of_isParallelepiped`,
  `Convex.interiorCoveringNumber_eq_two_pow_of_isParallelepiped`,
  `Convex.HadwigerCoveringConjecture`,
  `Convex.HadwigerCoveringConjecture.hadwigerIlluminationConjecture`,
  `Convex.hadwigerCoveringConjecture_zero`, `Convex.hadwigerCoveringConjecture_one`.

## References

* Antal Joós, *Covering the Crosspolytope with Crosspolytopes*, arXiv:2305.00569 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped Pointwise Topology

namespace Convex

/-! ### 1. Interior covering number and the Boltyanski--Martini--Soltan bridge -/

section InteriorCoveringBasic
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E]

/-- The **interior translation covering number** `interiorCoveringNumber K` ($c(K)$) in `ℕ`:
`(coveringNumberBy K (interior K)).toNat`. Guard callers with `IsConvexBody K` to avoid the
totalized `ENat.toNat ⊤ = 0` default. -/
noncomputable def interiorCoveringNumber (K : Set E) : ℕ := (coveringNumberBy K (interior K)).toNat

theorem interiorCoveringNumber_def (K : Set E) :
    interiorCoveringNumber K = (coveringNumberBy K (interior K)).toNat := rfl
end InteriorCoveringBasic

section InteriorCoveringNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every full-dimensional convex body `K` satisfies `coveringNumberBy K (interior K) < ⊤`. -/
theorem coveringNumberBy_interior_lt_top {K : Set E} (hK : IsConvexBody K) :
    coveringNumberBy K (interior K) < ⊤ := by
  classical
  rw [coveringNumberBy_lt_top_iff]; obtain ⟨c, hc⟩ := hK.nonempty_interior
  obtain ⟨S, hS⟩ := hK.isCompact.elim_finite_subcover (fun z : K ↦ ((z : E) - c) +ᵥ interior K)
    (fun _ ↦ isOpen_interior.vadd _)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, ⟨c, hc, by simp [vadd_eq_add]⟩⟩
  exact ⟨S.image (fun z : K ↦ (z : E) - c), fun z hz ↦
    let ⟨y, hyS, hzy⟩ := mem_iUnion₂.mp (hS hz)
    mem_iUnion₂.mpr ⟨(y : E) - c, Finset.mem_image_of_mem _ hyS, hzy⟩⟩

/-- Coercion of `interiorCoveringNumber K` to `ℕ∞` equals `coveringNumberBy K (interior K)`. -/
theorem coe_interiorCoveringNumber {K : Set E} (hK : IsConvexBody K) :
    (interiorCoveringNumber K : ℕ∞) = coveringNumberBy K (interior K) :=
  ENat.natCast_toNat (coveringNumberBy_interior_lt_top hK).ne

/-- Order bridge between `interiorCoveringNumber K` and `coveringNumberBy K (interior K)`. -/
theorem interiorCoveringNumber_le_iff {K : Set E} (hK : IsConvexBody K) {m : ℕ} :
    interiorCoveringNumber K ≤ m ↔ coveringNumberBy K (interior K) ≤ (m : ℕ∞) := by
  rw [← coe_interiorCoveringNumber hK]; exact_mod_cast Iff.rfl

/-- Every full-dimensional convex body `K` satisfies `1 ≤ interiorCoveringNumber K`. -/
theorem interiorCoveringNumber_pos {K : Set E} (hK : IsConvexBody K) :
    1 ≤ interiorCoveringNumber K := by
  by_contra hlt
  have hcov0 : coveringNumberBy K (interior K) = 0 :=
    le_antisymm ((interiorCoveringNumber_le_iff hK).mp (by omega)) bot_le
  exact hK.nonempty.ne_empty (coveringNumberBy_eq_zero_iff.mp hcov0)

/-- Affine invariance of `Convex.interiorCoveringNumber` in finite-dimensional normed spaces. -/
theorem interiorCoveringNumber_image_affineEquiv {F : Type*} [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ᵃ[ℝ] F) (K : Set E) :
    interiorCoveringNumber (e '' K) = interiorCoveringNumber K := by
  have hint : interior (e '' K) = e '' interior K :=
    (e.toContinuousAffineEquiv.toHomeomorph.image_interior K).symm
  rw [interiorCoveringNumber_def, interiorCoveringNumber_def, hint, coveringNumberBy_image]

/-- **Boltyanski--Martini--Soltan criterion** (`ℕ∞` form): for `hK : IsConvexBody K` and `1 ≤ m`,
`coveringNumberBy K (interior K) ≤ m ↔ coveringFunctional K m < 1`. -/
theorem coveringNumberBy_interior_le_iff_coveringFunctional_lt_one [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    coveringNumberBy K (interior K) ≤ (m : ℕ∞) ↔ coveringFunctional K m < 1 := by
  have hbms : coveringNumberBy K (interior K) ≤ (m : ℕ∞) ↔
      ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ X : Finset E, X.card ≤ m ∧ K ⊆ ⋃ x ∈ X, (x +ᵥ (lam • K)) :=
    (boltyanski_martini_soltan_tfae hK.convex hK.isCompact hK.nonempty_interior m).out 2 3
  rw [hbms]; refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨lam, ⟨hlam0, hlam1⟩, X, hcard, hcov⟩
    exact (coveringFunctional_le_of_isHomotheticCover
      ⟨hlam0, hcard, by simpa only [← homotheticTranslate_def] using hcov⟩).trans_lt hlam1
  · obtain ⟨lam, ⟨X, hX⟩, hlam1⟩ :=
      exists_lt_of_csInf_lt (nonempty_setOf_isHomotheticCover K hm) hlt
    exact ⟨lam, ⟨hX.lam_pos, hlam1⟩, X, hX.card_le,
      by simpa only [homotheticTranslate_def] using hX.subset_biUnion⟩

/-- **Boltyanski--Martini--Soltan criterion** (`ℕ` form): for `hK : IsConvexBody K` and `1 ≤ m`,
`interiorCoveringNumber K ≤ m ↔ coveringFunctional K m < 1`. -/
theorem interiorCoveringNumber_le_iff_coveringFunctional_lt_one [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    interiorCoveringNumber K ≤ m ↔ coveringFunctional K m < 1 :=
  (interiorCoveringNumber_le_iff hK).trans
    (coveringNumberBy_interior_le_iff_coveringFunctional_lt_one hK hm)

/-- Dimension lower bound: `Module.finrank ℝ E + 1 ≤ interiorCoveringNumber K`. -/
theorem finrank_add_one_le_interiorCoveringNumber [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) : Module.finrank ℝ E + 1 ≤ interiorCoveringNumber K := by
  rcases eq_or_ne (Module.finrank ℝ E) 0 with hd0 | hd_ne
  · rw [hd0, zero_add]; exact interiorCoveringNumber_pos hK
  · have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hd_ne)
    by_contra hlt; have hm₁ : 1 ≤ interiorCoveringNumber K := interiorCoveringNumber_pos hK
    have hlt1 := (interiorCoveringNumber_le_iff_coveringFunctional_lt_one hK hm₁).mp le_rfl
    have heq1 := coveringFunctional_eq_one_of_le_finrank hK hm₁ (by omega)
    exact lt_irrefl (1 : ℝ) (heq1 ▸ hlt1)
end InteriorCoveringNormed

/-! ### 2. Parallel-chord Minkowski $K$-distance -/

section ChordDistBasic
variable {E : Type*} [PseudoMetricSpace E] [AddCommGroup E] [Module ℝ E]

/-- Maximum length of a chord `[r, s]` (`r, s ∈ K`) parallel to `q - p`. -/
noncomputable def maxParallelChordLength (K : Set E) (p q : E) : ℝ :=
  sSup {d : ℝ | ∃ r ∈ K, ∃ s ∈ K, (∃ t : ℝ, s - r = t • (q - p)) ∧ d = dist r s}

theorem maxParallelChordLength_def (K : Set E) (p q : E) :
    maxParallelChordLength K p q =
      sSup {d : ℝ | ∃ r ∈ K, ∃ s ∈ K, (∃ t : ℝ, s - r = t • (q - p)) ∧ d = dist r s} := rfl

/-- Symmetry of `Convex.maxParallelChordLength` in the endpoints `p, q`. -/
theorem maxParallelChordLength_symm (K : Set E) (p q : E) :
    maxParallelChordLength K p q = maxParallelChordLength K q p := by
  rw [maxParallelChordLength_def, maxParallelChordLength_def]; congr 1; ext d
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ exists_congr fun s ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by rw [neg_smul, ← smul_neg, neg_sub, ht]⟩,
    fun ⟨t, ht⟩ ↦ ⟨-t, by rw [neg_smul, ← smul_neg, neg_sub, ht]⟩⟩

/-- The **parallel-chord $K$-distance** ($d_K(p, q)$): `0` when `p = q`, and
`2 * dist p q / maxParallelChordLength K p q` when `p ≠ q`. -/
noncomputable def minkowskiChordDist (K : Set E) (p q : E) : ℝ :=
  @ite _ (p = q) (Classical.propDecidable _) 0 (2 * dist p q / maxParallelChordLength K p q)

theorem minkowskiChordDist_def (K : Set E) (p q : E) :
    minkowskiChordDist K p q = @ite _ (p = q) (Classical.propDecidable _) 0
      (2 * dist p q / maxParallelChordLength K p q) := rfl

/-- `Convex.minkowskiChordDist` vanishes on the diagonal. -/
@[simp] theorem minkowskiChordDist_self (K : Set E) (p : E) : minkowskiChordDist K p p = 0 := by
  simp [minkowskiChordDist]

/-- Off-diagonal evaluation of `Convex.minkowskiChordDist`. -/
theorem minkowskiChordDist_eq_of_ne {K : Set E} {p q : E} (hpq : p ≠ q) :
    minkowskiChordDist K p q = 2 * dist p q / maxParallelChordLength K p q := by
  simp [minkowskiChordDist, hpq]

/-- Symmetry of `Convex.minkowskiChordDist` in `p` and `q`. -/
theorem minkowskiChordDist_symm (K : Set E) (p q : E) :
    minkowskiChordDist K p q = minkowskiChordDist K q p := by
  by_cases hpq : p = q; · subst hpq; rfl
  · rw [minkowskiChordDist_eq_of_ne hpq, minkowskiChordDist_eq_of_ne (Ne.symm hpq), dist_comm,
      maxParallelChordLength_symm]
end ChordDistBasic

section ChordDistNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a full-dimensional convex body `K`, parallel chord lengths are bounded above. -/
theorem bddAbove_parallelChordLengths {K : Set E} (hK : IsConvexBody K) (p q : E) :
    BddAbove {d : ℝ | ∃ r ∈ K, ∃ s ∈ K, (∃ t : ℝ, s - r = t • (q - p)) ∧ d = dist r s} := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hK.isBounded
  exact ⟨C, fun _ ⟨r, hr, s, hs, _, hEq⟩ ↦ hEq ▸ hC hr hs⟩

/-- For a full-dimensional convex body `K` and `p ≠ q`, `0 < maxParallelChordLength K p q`. -/
theorem maxParallelChordLength_pos {K : Set E} (hK : IsConvexBody K) {p q : E} (hpq : p ≠ q) :
    0 < maxParallelChordLength K p q := by
  obtain ⟨c, hc⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have hnorm : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
  let t : ℝ := ε / (2 * ‖q - p‖); have ht_pos : 0 < t := by positivity
  have ht_mul : t * ‖q - p‖ = ε / 2 := by simp only [t]; field_simp [hnorm.ne']
  have hs_mem : c + t • (q - p) ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le, ht_mul]
    linarith
  have hd_eq : dist c (c + t • (q - p)) = ε / 2 := by
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg ht_pos.le, ht_mul]
  exact lt_of_lt_of_le (half_pos hε) <| le_csSup (bddAbove_parallelChordLengths hK p q)
    ⟨c, interior_subset hc, c + t • (q - p), hs_mem, ⟨t, add_sub_cancel_left _ _⟩, hd_eq.symm⟩

/-- For a full-dimensional convex body `K` and `p ≠ q`, `0 < minkowskiChordDist K p q`. -/
theorem minkowskiChordDist_pos_of_ne {K : Set E} (hK : IsConvexBody K) {p q : E} (hpq : p ≠ q) :
    0 < minkowskiChordDist K p q := by
  rw [minkowskiChordDist_eq_of_ne hpq]
  exact div_pos (mul_pos zero_lt_two (dist_pos.mpr hpq)) (maxParallelChordLength_pos hK hpq)

/-- Nonnegativity of `Convex.minkowskiChordDist` for a full-dimensional convex body `K`. -/
theorem minkowskiChordDist_nonneg {K : Set E} (hK : IsConvexBody K) (p q : E) :
    0 ≤ minkowskiChordDist K p q := by
  by_cases hpq : p = q; · simp [hpq]
  · exact (minkowskiChordDist_pos_of_ne hK hpq).le

/-- Homothetic containment lower bound: if `p, q ∈ homotheticTranslate K lam u` with `0 < lam`,
then `(1 / 2) * minkowskiChordDist K p q ≤ lam`. -/
theorem half_minkowskiChordDist_le_of_mem_homotheticTranslate {K : Set E} (hK : IsConvexBody K)
    {lam : ℝ} (hlam : 0 < lam) {u p q : E}
    (hp : p ∈ homotheticTranslate K lam u) (hq : q ∈ homotheticTranslate K lam u) :
    (1 / 2 : ℝ) * minkowskiChordDist K p q ≤ lam := by
  by_cases hpq : p = q; · simp [hpq, hlam.le]
  · obtain ⟨r, hr, rfl⟩ := mem_homotheticTranslate_iff.mp hp
    obtain ⟨s, hs, rfl⟩ := mem_homotheticTranslate_iff.mp hq
    have hdiff : u + lam • s - (u + lam • r) = lam • (s - r) := by
      rw [add_sub_add_left_eq_sub, smul_sub]
    have hpar : s - r = lam⁻¹ • ((u + lam • s) - (u + lam • r)) := by
      rw [hdiff, inv_smul_smul₀ hlam.ne']
    have hdist_eq : dist (u + lam • r) (u + lam • s) = lam * dist r s := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hlam.le,
        ← dist_eq_norm, dist_comm]
    have hL_pos : 0 < maxParallelChordLength K (u + lam • r) (u + lam • s) :=
      maxParallelChordLength_pos hK hpq
    have hrs_le : dist r s ≤ maxParallelChordLength K (u + lam • r) (u + lam • s) :=
      le_csSup (bddAbove_parallelChordLengths hK _ _) ⟨r, hr, s, hs, ⟨lam⁻¹, hpar⟩, rfl⟩
    rw [minkowskiChordDist_eq_of_ne hpq,
      show (1 / 2 : ℝ) * (2 * dist (u + lam • r) (u + lam • s) /
          maxParallelChordLength K (u + lam • r) (u + lam • s)) =
        dist (u + lam • r) (u + lam • s) /
          maxParallelChordLength K (u + lam • r) (u + lam • s) by ring,
      div_le_iff₀ hL_pos, hdist_eq]
    exact mul_le_mul_of_nonneg_left hrs_le hlam.le

/-- Segment containment lower bound: if `segment ℝ p q ⊆ homotheticTranslate K lam u` (`0 < lam`),
then `(1 / 2) * minkowskiChordDist K p q ≤ lam`. -/
theorem half_minkowskiChordDist_le_of_segment_subset {K : Set E} (hK : IsConvexBody K)
    {lam : ℝ} (hlam : 0 < lam) {u p q : E}
    (hseg : segment ℝ p q ⊆ homotheticTranslate K lam u) :
    (1 / 2 : ℝ) * minkowskiChordDist K p q ≤ lam :=
  half_minkowskiChordDist_le_of_mem_homotheticTranslate hK hlam
    (hseg (left_mem_segment ℝ p q)) (hseg (right_mem_segment ℝ p q))

/-- In any real normed space `E`, `minkowskiChordDist (Metric.closedBall 0 1) p q = dist p q`. -/
theorem minkowskiChordDist_closedBall_zero_one (p q : E) :
    minkowskiChordDist (Metric.closedBall (0 : E) 1) p q = dist p q := by
  by_cases hpq : p = q; · simp [hpq]
  · have hnorm : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
    let u : E := ‖q - p‖⁻¹ • (q - p)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have hu_mem : u ∈ Metric.closedBall (0 : E) 1 := by simp [hu_norm]
    have hnu_mem : -u ∈ Metric.closedBall (0 : E) 1 := by simp [hu_norm]
    have hdist_two : dist (-u) u = 2 := by
      rw [dist_eq_norm, show -u - u = (-2 : ℝ) • u by module, norm_smul, hu_norm]; norm_num
    have hpar : u - (-u) = (2 * ‖q - p‖⁻¹) • (q - p) := by simp only [u]; module
    have hmax : maxParallelChordLength (Metric.closedBall (0 : E) 1) p q = 2 := by
      refine IsGreatest.csSup_eq ⟨⟨-u, hnu_mem, u, hu_mem, ⟨2 * ‖q - p‖⁻¹, hpar⟩, hdist_two.symm⟩,
        ?_⟩
      rintro _ ⟨r, hr, s, hs, -, rfl⟩
      calc dist r s ≤ dist r 0 + dist 0 s := dist_triangle r 0 s
        _ ≤ 1 + 1 := add_le_add hr (by simpa [dist_comm] using hs)
        _ = 2 := by norm_num
    rw [minkowskiChordDist_eq_of_ne hpq, hmax]; ring

/-- For the Euclidean unit ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1` (`1 ≤ d`),
`minkowskiChordDist` equals `dist p q`. -/
theorem minkowskiChordDist_closedBall_eq_dist {d : ℕ} (hd : 1 ≤ d)
    (p q : EuclideanSpace ℝ (Fin d)) :
    minkowskiChordDist (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) p q = dist p q := by
  rcases d with _ | d; · omega
  · exact minkowskiChordDist_closedBall_zero_one p q
end ChordDistNormed

/-! ### 3. Parallelepipeds and Hadwiger's covering conjecture -/

section HadwigerCovering

/-- A subset `K` of `EuclideanSpace ℝ (Fin d)` is an affine **parallelepiped** if it is the image
of `Convex.symmUnitCube d` under an affine equivalence of `EuclideanSpace ℝ (Fin d)`. -/
def IsParallelepiped {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d), K = e '' symmUnitCube d

theorem isParallelepiped_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsParallelepiped K = (∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      K = e '' symmUnitCube d) := rfl

@[simp, grind =] theorem isParallelepiped_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} :
    IsParallelepiped K ↔ ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      K = e '' symmUnitCube d := Iff.rfl

/-- The symmetric unit cube `Convex.symmUnitCube d` is a parallelepiped. -/
theorem isParallelepiped_symmUnitCube (d : ℕ) : IsParallelepiped (symmUnitCube d) :=
  ⟨AffineEquiv.refl ℝ _, by simp⟩

/-- Every parallelepiped in `EuclideanSpace ℝ (Fin d)` is a full-dimensional convex body. -/
theorem IsParallelepiped.isConvexBody {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsParallelepiped K) : IsConvexBody K := by
  obtain ⟨e, rfl⟩ := hK; exact (isConvexBody_symmUnitCube d).image_affineEquiv e

/-- The empty set is never a parallelepiped. -/
theorem not_isParallelepiped_empty (d : ℕ) :
    ¬ IsParallelepiped (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  fun h ↦ not_isConvexBody_empty h.isConvexBody

/-- Characterization of `Convex.IsParallelepiped` via affine images of the `[0, 1]^d` unit cube. -/
theorem isParallelepiped_iff_exists_Icc_zero_one {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} :
    IsParallelepiped K ↔ ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      K = e '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let dbl : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ (2 : ℝ) • x, invFun := fun x ↦ (1 / 2 : ℝ) • x
      map_add' := fun x y ↦ smul_add 2 x y
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply]; module
      left_inv := fun _ ↦ by module, right_inv := fun _ ↦ by module }
  let e₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    dbl.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ (-ones))
  have he₀_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : (e₀ x) i = 2 * x i - 1 := by
    change (-ones + (2 : ℝ) • x) i = 2 * x i - 1
    simp only [ones, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcube_eq : e₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
      symmUnitCube d := by
    ext y; simp only [mem_image, mem_symmUnitCube_iff, mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩ i
      rw [he₀_apply, abs_le]; exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · refine ⟨WithLp.toLp 2 (fun i ↦ (y i + 1) / 2), fun i ↦ ?_, ?_⟩
      · have hi := abs_le.mp (hy i); exact ⟨by dsimp; linarith, by dsimp; linarith⟩
      · ext i; rw [he₀_apply]; dsimp; ring
  rw [isParallelepiped_iff]
  exact ⟨fun ⟨e, hK⟩ ↦ ⟨e₀.trans e, by rw [hK, ← hcube_eq, image_image]; rfl⟩,
    fun ⟨e, hK⟩ ↦ ⟨e₀.symm.trans e, by rw [hK, ← hcube_eq]; ext z; simp⟩⟩

/-- Every `d`-dimensional parallelepiped `K` has `coveringNumberBy K (interior K) = 2 ^ d`. -/
theorem coveringNumberBy_interior_eq_two_pow_of_isParallelepiped {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsParallelepiped K) :
    coveringNumberBy K (interior K) = (2 : ℕ∞) ^ d := by
  obtain ⟨e, rfl⟩ := hK
  let φ : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hQ_eq : φ '' Metric.closedBall (0 : Fin d → ℝ) 1 = symmUnitCube d := by
    ext x; simp only [mem_image, mem_symmUnitCube_iff]
    refine ⟨?_, fun hx ↦ ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      simpa [φ, Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp hy) i
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; simpa [φ, Real.norm_eq_abs] using hx i
  have hint_e : interior (e '' symmUnitCube d) = e '' interior (symmUnitCube d) :=
    (e.toContinuousAffineEquiv.toHomeomorph.image_interior _).symm
  have hint_φ : interior (φ '' Metric.closedBall (0 : Fin d → ℝ) 1) =
      φ '' interior (Metric.closedBall (0 : Fin d → ℝ) 1) :=
    (φ.toHomeomorph.image_interior _).symm
  rw [hint_e, coveringNumberBy_image e, ← hQ_eq, hint_φ]
  change coveringNumberBy (φ.toLinearEquiv.toAffineEquiv '' Metric.closedBall (0 : Fin d → ℝ) 1)
    (φ.toLinearEquiv.toAffineEquiv '' interior (Metric.closedBall (0 : Fin d → ℝ) 1)) = (2 : ℕ∞) ^ d
  rw [coveringNumberBy_image, coveringNumberBy_closedBall_pi_interior]

/-- Every `d`-dimensional parallelepiped `K` has `interiorCoveringNumber K = 2 ^ d` in `ℕ`. -/
theorem interiorCoveringNumber_eq_two_pow_of_isParallelepiped {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsParallelepiped K) :
    interiorCoveringNumber K = 2 ^ d := by
  rw [interiorCoveringNumber_def, coveringNumberBy_interior_eq_two_pow_of_isParallelepiped hK,
    show (2 : ℕ∞) ^ d = ((2 ^ d : ℕ) : ℕ∞) by norm_cast]; rfl

/-- **Hadwiger's Covering Conjecture** in dimension `d` (Hadwiger 1957; Levi 1955 for `d = 2`):
every full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin d)` satisfies
`interiorCoveringNumber K ≤ 2 ^ d`, with equality if and only if `K` is a parallelepiped. Stated
as a `Prop` under standard Lean axioms. -/
def HadwigerCoveringConjecture (d : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
    interiorCoveringNumber K ≤ 2 ^ d ∧ (interiorCoveringNumber K = 2 ^ d ↔ IsParallelepiped K)

theorem hadwigerCoveringConjecture_def (d : ℕ) :
    HadwigerCoveringConjecture d = (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      interiorCoveringNumber K ≤ 2 ^ d ∧
        (interiorCoveringNumber K = 2 ^ d ↔ IsParallelepiped K)) := rfl

@[simp, grind =] theorem hadwigerCoveringConjecture_iff {d : ℕ} :
    HadwigerCoveringConjecture d ↔ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      interiorCoveringNumber K ≤ 2 ^ d ∧
        (interiorCoveringNumber K = 2 ^ d ↔ IsParallelepiped K) := Iff.rfl

/-- `Convex.HadwigerCoveringConjecture d` implies `Convex.HadwigerIlluminationConjecture d`. -/
theorem HadwigerCoveringConjecture.hadwigerIlluminationConjecture {d : ℕ}
    (h : HadwigerCoveringConjecture d) : HadwigerIlluminationConjecture d := by
  rcases eq_or_ne d 0 with rfl | hd; · exact hadwigerIlluminationConjecture_zero
  · rw [hadwigerIlluminationConjecture_iff]; intro K hconv hcomp hint
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h0 ↦ by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, Nat.pos_of_ne_zero hd⟩) h0
      norm_num at this⟩⟩
    have hK : IsConvexBody K := isConvexBody_iff.mpr ⟨hconv, hcomp, hint⟩
    rw [pointIlluminationNumber_eq_coveringNumber_interior hconv hcomp hint,
      show (2 : ℕ∞) ^ d = ((2 ^ d : ℕ) : ℕ∞) by norm_cast]
    exact (interiorCoveringNumber_le_iff hK).mp (h K hK).1

/-- Base case `d = 0` of Hadwiger's covering conjecture. -/
theorem hadwigerCoveringConjecture_zero : HadwigerCoveringConjecture 0 := fun K hK ↦ by
  have hK_univ : K = univ := by
    ext x; obtain ⟨y, hy⟩ := hK.nonempty; simpa [Subsingleton.elim x y] using hy
  have hcube_univ : symmUnitCube 0 = univ := by
    ext x; simp [Subsingleton.elim x 0, zero_mem_symmUnitCube 0]
  have hP : IsParallelepiped K := ⟨AffineEquiv.refl ℝ _, by simp [hK_univ, hcube_univ]⟩
  have hcov := interiorCoveringNumber_eq_two_pow_of_isParallelepiped hP
  exact ⟨hcov.le, ⟨fun _ ↦ hP, fun _ ↦ hcov⟩⟩

/-- Base case `d = 1` of Hadwiger's covering conjecture. -/
theorem hadwigerCoveringConjecture_one : HadwigerCoveringConjecture 1 := fun K hK ↦ by
  let eL : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 0, invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext i; rw [Subsingleton.elim i 0], right_inv := fun _ ↦ rfl }
  let e : EuclideanSpace ℝ (Fin 1) ≃ᴬ[ℝ] ℝ := eL.toAffineEquiv.toContinuousAffineEquiv
  let S : Set ℝ := e '' K
  have hS_comp : IsCompact S := hK.isCompact.image e.continuous
  have hS_ne : S.Nonempty := hK.nonempty.image e
  have hS_int : (interior S).Nonempty :=
    (show interior S = e '' interior K from (e.toHomeomorph.image_interior K).symm) ▸
      hK.nonempty_interior.image e
  have hS_eq : S = Set.Icc (sInf S) (sSup S) :=
    Subset.antisymm (fun _ hx ↦ ⟨csInf_le hS_comp.bddBelow hx, le_csSup hS_comp.bddAbove hx⟩)
      ((hK.convex.linear_image eL.toLinearMap).ordConnected.out
        (hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow)
        (hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove))
  have hab : sInf S < sSup S := by
    by_contra h; obtain ⟨x, hx⟩ := hS_int; rw [hS_eq] at hx
    rcases lt_or_eq_of_le (not_lt.mp h) with hlt | heq
    · rw [Set.Icc_eq_empty (not_le.mpr hlt), interior_empty] at hx; exact hx
    · rw [heq, Set.Icc_self, interior_singleton] at hx; exact hx
  let a : ℝ := sInf S; let b : ℝ := sSup S; have hba_pos : 0 < b - a := sub_pos.mpr hab
  let lin : ℝ ≃ₗ[ℝ] ℝ :=
    { toFun := fun r ↦ (b - a) / 2 * r, invFun := fun r ↦ 2 / (b - a) * r
      map_add' := fun r s ↦ mul_add _ r s
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
      left_inv := fun _ ↦ by field_simp [hba_pos.ne']
      right_inv := fun _ ↦ by field_simp [hba_pos.ne'] }
  let f : ℝ ≃ᵃ[ℝ] ℝ := lin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℝ ((a + b) / 2))
  have hf_apply (r : ℝ) : f r = (a + b) / 2 + (b - a) / 2 * r := rfl
  have hP : IsParallelepiped K := by
    refine ⟨eL.toAffineEquiv.trans (f.trans eL.symm.toAffineEquiv), ?_⟩; ext x
    have hxK : x ∈ K ↔ eL x ∈ Set.Icc a b := by
      have : x ∈ K ↔ e x ∈ S := ⟨fun hx ↦ ⟨x, hx, rfl⟩,
        fun ⟨y, hy, hEq⟩ ↦ e.injective hEq ▸ hy⟩
      rwa [hS_eq] at this
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨hx₁, hx₂⟩ := hxK.mp hx
      refine ⟨WithLp.toLp 2 (fun _ ↦ (2 * eL x - (a + b)) / (b - a)), ?_, ?_⟩
      · rw [mem_symmUnitCube_iff]; intro _; rw [abs_le]
        exact ⟨(le_div_iff₀ hba_pos).mpr (by dsimp; linarith),
          (div_le_iff₀ hba_pos).mpr (by dsimp; linarith)⟩
      · apply eL.injective; change f ((2 * eL x - (a + b)) / (b - a)) = eL x; rw [hf_apply]
        have hmul : (b - a) / 2 * ((2 * eL x - (a + b)) / (b - a)) = eL x - (a + b) / 2 := by
          field_simp [hba_pos.ne']
        linarith
    · rintro ⟨y, hy, rfl⟩; rw [hxK]
      have hy0 := abs_le.mp (mem_symmUnitCube_iff.mp hy 0)
      change f (y 0) ∈ Set.Icc a b; rw [hf_apply]; exact ⟨by nlinarith, by nlinarith⟩
  have hcov := interiorCoveringNumber_eq_two_pow_of_isParallelepiped hP
  exact ⟨hcov.le, ⟨fun _ ↦ hP, fun _ ↦ hcov⟩⟩
end HadwigerCovering

end Convex
