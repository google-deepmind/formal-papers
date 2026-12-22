module

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import PaperLib.Analysis.QuasiArithmeticMean.WeightedGrid
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local-to-Global Midpoint Generators on Real Intervals

This module constructs local midpoint generators via `MeasureTheory.wqmDyadicExt`, proves affine
uniqueness for continuous strictly monotone midpoint-representing functions on compact
subintervals, and glues them into a global continuous, strictly increasing midpoint generator
`MeasureTheory.wqmGlobalMidGen` on any nondegenerate convex set `I ⊆ ℝ`.

## Main declarations

* `MeasureTheory.wqmLocalGen`, `MeasureTheory.wqmLocalGen_def`,
  `MeasureTheory.wqmLocalGen_apply`, `MeasureTheory.wqmLocalGen_mem_Icc`,
  `MeasureTheory.wqmDyadicExt_wqmLocalGen`, `MeasureTheory.wqmLocalGen_dyadicExt`,
  `MeasureTheory.wqmLocalGen_strictMonoOn`, `MeasureTheory.wqmLocalGen_continuousOn`,
  `MeasureTheory.wqmLocalGen_mid`.
* `MeasureTheory.wqm_midpoint_affine`.
* `MeasureTheory.wqmNormGen`, `MeasureTheory.wqmNormGen_def`, `MeasureTheory.wqmNormGen_left`,
  `MeasureTheory.wqmNormGen_compat`.
* `MeasureTheory.wqmGlobalMidGen`, `MeasureTheory.wqmGlobalMidGen_def`,
  `MeasureTheory.wqmGlobalMidGen_left`, `MeasureTheory.wqmGlobalMidGen_eq_normGen`,
  `MeasureTheory.wqmGlobalMidGen_strictMonoOn`, `MeasureTheory.wqmGlobalMidGen_continuousOn`,
  `MeasureTheory.wqmGlobalMidGen_mid`.

## References

* Daniel Lazarev, *A Structural Characterization of Entropy Functionals*, arXiv:2608.13917
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

section LocalAndGlobalMidpointGenerator

/-- Local continuous midpoint generator on `[a, b]`, defined as the interval inverse of
`wqmDyadicExt M a b` on `[0, 1]`. -/
noncomputable def wqmLocalGen (M : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  Real.invOnSet (wqmDyadicExt M a b) (Set.Icc 0 1)

/-- Definitional expansion of `MeasureTheory.wqmLocalGen`. -/
theorem wqmLocalGen_def (M : ℝ → ℝ → ℝ) (a b : ℝ) :
    wqmLocalGen M a b = Real.invOnSet (wqmDyadicExt M a b) (Set.Icc 0 1) :=
  rfl

/-- Evaluation form of `MeasureTheory.wqmLocalGen`. -/
@[simp]
theorem wqmLocalGen_apply (M : ℝ → ℝ → ℝ) (a b x : ℝ) :
    wqmLocalGen M a b x = Real.invOnSet (wqmDyadicExt M a b) (Set.Icc 0 1) x :=
  rfl

/-- `wqmLocalGen M a b` maps `[a, b]` into `[0, 1]`. -/
lemma wqmLocalGen_mem_Icc {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    wqmLocalGen M a b x ∈ Set.Icc 0 1 := by
  rw [← wqmDyadicExt_image_eq hI hM_cont hM_mono hM_idem ha hb hab] at hx
  exact Real.invOnSet_mem_of_mem_image hx

/-- `wqmDyadicExt M a b` is a right inverse to `wqmLocalGen M a b` on `[a, b]`. -/
lemma wqmDyadicExt_wqmLocalGen {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    wqmDyadicExt M a b (wqmLocalGen M a b x) = x := by
  rw [← wqmDyadicExt_image_eq hI hM_cont hM_mono hM_idem ha hb hab] at hx
  exact Real.apply_invOnSet_of_mem_image hx

/-- `wqmLocalGen M a b` is a left inverse to `wqmDyadicExt M a b` on `[0, 1]`. -/
lemma wqmLocalGen_dyadicExt {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    wqmLocalGen M a b (wqmDyadicExt M a b t) = t :=
  Real.invOnSet_apply_of_injOn
    (wqmDyadicExt_strictMonoOn hI hM_mono hM_idem ha hb hab).injOn ht

/-- `wqmLocalGen M a b` is strictly increasing on `[a, b]`. -/
lemma wqmLocalGen_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    StrictMonoOn (wqmLocalGen M a b) (Set.Icc a b) := by
  rw [← wqmDyadicExt_image_eq hI hM_cont hM_mono hM_idem ha hb hab]
  exact Real.strictMonoOn_invOnSet (wqmDyadicExt_strictMonoOn hI hM_mono hM_idem ha hb hab)

/-- `wqmLocalGen M a b` is continuous on `[a, b]`. -/
lemma wqmLocalGen_continuousOn {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ContinuousOn (wqmLocalGen M a b) (Set.Icc a b) := by
  rw [← wqmDyadicExt_image_eq hI hM_cont hM_mono hM_idem ha hb hab]
  exact Real.continuousOn_invOnSet (convex_Icc 0 1)
    (wqmDyadicExt_continuousOn hI hM_cont hM_mono hM_idem ha hb hab)
    (Or.inl (wqmDyadicExt_strictMonoOn hI hM_mono hM_idem ha hb hab))

/-- `wqmLocalGen M a b` satisfies the midpoint equation `φ (M x y) = (φ x + φ y) / 2` on
`[a, b]`. -/
lemma wqmLocalGen_mid {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    wqmLocalGen M a b (M x y) = (wqmLocalGen M a b x + wqmLocalGen M a b y) / 2 := by
  have hx01 := wqmLocalGen_mem_Icc hI hM_cont hM_mono hM_idem ha hb hab hx
  have hy01 := wqmLocalGen_mem_Icc hI hM_cont hM_mono hM_idem ha hb hab hy
  have hmid01 : (wqmLocalGen M a b x + wqmLocalGen M a b y) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx01.1, hy01.1], by linarith [hx01.2, hy01.2]⟩
  have h_ext := wqmDyadicExt_mid hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hab hx01 hy01
  rw [wqmDyadicExt_wqmLocalGen hI hM_cont hM_mono hM_idem ha hb hab hx,
    wqmDyadicExt_wqmLocalGen hI hM_cont hM_mono hM_idem ha hb hab hy] at h_ext
  rw [← h_ext]
  exact wqmLocalGen_dyadicExt hI hM_mono hM_idem ha hb hab hmid01

private lemma wqm_midpoint_eq_of_endpoints {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (Set.Icc a b)) (hφ₁_mono : StrictMonoOn φ₁ (Set.Icc a b))
    (hφ₁_mid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, φ₁ (M x y) = (φ₁ x + φ₁ y) / 2)
    (hφ₂_cont : ContinuousOn φ₂ (Set.Icc a b)) (hφ₂_mono : StrictMonoOn φ₂ (Set.Icc a b))
    (hφ₂_mid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, φ₂ (M x y) = (φ₂ x + φ₂ y) / 2)
    (ha_eq : φ₁ a = φ₂ a) (hb_eq : φ₁ b = φ₂ b) :
    ∀ x ∈ Set.Icc a b, φ₁ x = φ₂ x := by
  set c : ℝ := φ₁ a
  set d : ℝ := φ₁ b
  have hcd : c < d := hφ₁_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have himg1 : φ₁ '' Set.Icc a b = Set.Icc c d := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hab.le hφ₁_cont)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hφ₁_mono.monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1,
      hφ₁_mono.monotoneOn hx ⟨hab.le, le_rfl⟩ hx.2⟩
  have himg2 : φ₂ '' Set.Icc a b = Set.Icc c d := by
    have h1 := intermediate_value_Icc hab.le hφ₂_cont
    rw [← ha_eq, ← hb_eq] at h1
    refine Subset.antisymm ?_ h1
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ha_eq ▸ hφ₂_mono.monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1,
      hb_eq ▸ hφ₂_mono.monotoneOn hx ⟨hab.le, le_rfl⟩ hx.2⟩
  let g₁ : ℝ → ℝ := Real.invOnSet φ₁ (Set.Icc a b)
  let g₂ : ℝ → ℝ := Real.invOnSet φ₂ (Set.Icc a b)
  have hg_grid : ∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc a b) → StrictMonoOn φ (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, φ (M x y) = (φ x + φ y) / 2) →
      φ '' Set.Icc a b = Set.Icc c d → φ a = c → φ b = d →
      ∀ n k : ℕ, k ≤ 2 ^ n →
        Real.invOnSet φ (Set.Icc a b) (c + (k : ℝ) / (2 ^ n : ℝ) * (d - c)) =
          wqmDyadicGrid M a b n k := by
    intro φ _ hφ_m hφ_mid himg hfa hfb n
    induction n with
    | zero =>
      intro k hk
      have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
      have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
      · simpa [wqmDyadicGrid_zero_zero, hfa] using Real.invOnSet_apply_of_injOn hφ_m.injOn ha_mem
      · simpa [wqmDyadicGrid_zero_succ, hfb] using Real.invOnSet_apply_of_injOn hφ_m.injOn hb_mem
    | succ n ih =>
      intro k hk
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have hj : j ≤ 2 ^ n := by omega
        have hdiv : ((2 * j : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) = (j : ℝ) / (2 ^ n : ℝ) := by
          push_cast
          rw [pow_succ']
          ring
        rw [hdiv, wqmDyadicGrid_even, ih j hj]
      · have hj1 : j ≤ 2 ^ n := by omega
        have hj2 : j + 1 ≤ 2 ^ n := by omega
        let u : ℝ := c + (j : ℝ) / (2 ^ n : ℝ) * (d - c)
        let v : ℝ := c + ((j + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) * (d - c)
        have hu_mem : u ∈ Set.Icc c d := ⟨by
          have : 0 ≤ (j : ℝ) / (2 ^ n : ℝ) * (d - c) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hcd.le)
          linarith, by
          have hle1 : (j : ℝ) / (2 ^ n : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast hj1) (by positivity)
          nlinarith⟩
        have hv_mem : v ∈ Set.Icc c d := ⟨by
          have : 0 ≤ ((j + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) * (d - c) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hcd.le)
          linarith, by
          have hle1 : ((j + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast hj2) (by positivity)
          nlinarith⟩
        rw [← himg] at hu_mem hv_mem
        have hgu_mem : Real.invOnSet φ (Set.Icc a b) u ∈ Set.Icc a b :=
          Real.invOnSet_mem_of_mem_image hu_mem
        have hgv_mem : Real.invOnSet φ (Set.Icc a b) v ∈ Set.Icc a b :=
          Real.invOnSet_mem_of_mem_image hv_mem
        have hmid_mem :
            M (Real.invOnSet φ (Set.Icc a b) u) (Real.invOnSet φ (Set.Icc a b) v) ∈
              Set.Icc a b :=
          wqm_mid_mem_Icc hI hM_mono hM_idem ha hb hgu_mem hgv_mem
        have h_arg : c + ((2 * j + 1 : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) * (d - c) = (u + v) / 2 := by
          dsimp [u, v]
          push_cast
          rw [pow_succ']
          ring
        have hφ_val :
            φ (M (Real.invOnSet φ (Set.Icc a b) u) (Real.invOnSet φ (Set.Icc a b) v)) =
              (u + v) / 2 := by
          rw [hφ_mid _ hgu_mem _ hgv_mem, Real.apply_invOnSet_of_mem_image hu_mem,
            Real.apply_invOnSet_of_mem_image hv_mem]
        rw [h_arg, ← hφ_val, Real.invOnSet_apply_of_injOn hφ_m.injOn hmid_mem, wqmDyadicGrid_odd,
          ih j hj1, ih (j + 1) hj2]
  have hg1_grid := hg_grid φ₁ hφ₁_cont hφ₁_mono hφ₁_mid himg1 rfl rfl
  have hg2_grid := hg_grid φ₂ hφ₂_cont hφ₂_mono hφ₂_mid himg2 ha_eq.symm hb_eq.symm
  have hg1_cont : ContinuousOn g₁ (Set.Icc c d) := by
    rw [← himg1]
    exact Real.continuousOn_invOnSet (convex_Icc a b) hφ₁_cont (Or.inl hφ₁_mono)
  have hg2_cont : ContinuousOn g₂ (Set.Icc c d) := by
    rw [← himg2]
    exact Real.continuousOn_invOnSet (convex_Icc a b) hφ₂_cont (Or.inl hφ₂_mono)
  have hg_eq : ∀ u ∈ Set.Icc c d, g₁ u = g₂ u := by
    intro u hu
    let t : ℝ := (u - c) / (d - c)
    have hdc : 0 < d - c := sub_pos.mpr hcd
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hu.1) hdc.le,
        div_le_one_of_le₀ (sub_le_sub_right hu.2 c) hdc.le⟩
    obtain ⟨ns, ks, hks_le, hks_lim⟩ := wqm_dyadic_approx_Icc ht_mem
    let yseq : ℕ → ℝ := fun m ↦ c + ((ks m : ℝ) / (2 ^ ns m : ℝ)) * (d - c)
    have hy_mem : ∀ m, yseq m ∈ Set.Icc c d := by
      intro m
      have h0 : 0 ≤ (ks m : ℝ) / (2 ^ ns m : ℝ) := by positivity
      have h1 : (ks m : ℝ) / (2 ^ ns m : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hks_le m) (by positivity)
      exact ⟨by nlinarith, by nlinarith⟩
    have hy_lim : Tendsto yseq atTop (𝓝[Set.Icc c d] u) := by
      have hlim : Tendsto yseq atTop (𝓝 u) := by
        have h1 : Tendsto (fun m ↦ c + ((ks m : ℝ) / (2 ^ ns m : ℝ)) * (d - c)) atTop
            (𝓝 (c + t * (d - c))) :=
          tendsto_const_nhds.add (hks_lim.mul_const (d - c))
        have hut : c + t * (d - c) = u := by
          dsimp [t]
          field_simp [hdc.ne']
          ring
        rwa [hut] at h1
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall hy_mem)
    have h1_lim : Tendsto (fun m ↦ g₁ (yseq m)) atTop (𝓝 (g₁ u)) :=
      (hg1_cont u hu).tendsto.comp hy_lim
    have h2_lim : Tendsto (fun m ↦ g₂ (yseq m)) atTop (𝓝 (g₂ u)) :=
      (hg2_cont u hu).tendsto.comp hy_lim
    have h_congr : ∀ m, g₁ (yseq m) = g₂ (yseq m) := fun m ↦
      (hg1_grid (ns m) (ks m) (hks_le m)).trans (hg2_grid (ns m) (ks m) (hks_le m)).symm
    exact tendsto_nhds_unique h1_lim (h2_lim.congr fun m ↦ (h_congr m).symm)
  intro x hx
  have hx_img : φ₁ x ∈ Set.Icc c d := himg1 ▸ mem_image_of_mem φ₁ hx
  have hx_eq : x = g₂ (φ₁ x) := by
    have h1 : g₁ (φ₁ x) = x := Real.invOnSet_apply_of_injOn hφ₁_mono.injOn hx
    exact h1.symm.trans (hg_eq (φ₁ x) hx_img)
  have hx_img2 : φ₁ x ∈ φ₂ '' Set.Icc a b := himg2 ▸ hx_img
  calc φ₁ x = φ₂ (g₂ (φ₁ x)) := (Real.apply_invOnSet_of_mem_image hx_img2).symm
    _ = φ₂ x := by rw [← hx_eq]

/-- **Affine uniqueness on compact intervals**: any two continuous strictly increasing midpoint
generators for `M` on `[a, b]` have identical affine normalizations. -/
lemma wqm_midpoint_affine {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (Set.Icc a b)) (hφ₁_mono : StrictMonoOn φ₁ (Set.Icc a b))
    (hφ₁_mid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, φ₁ (M x y) = (φ₁ x + φ₁ y) / 2)
    (hφ₂_cont : ContinuousOn φ₂ (Set.Icc a b)) (hφ₂_mono : StrictMonoOn φ₂ (Set.Icc a b))
    (hφ₂_mid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, φ₂ (M x y) = (φ₂ x + φ₂ y) / 2) :
    ∀ x ∈ Set.Icc a b, (φ₂ x - φ₂ a) / (φ₂ b - φ₂ a) = (φ₁ x - φ₁ a) / (φ₁ b - φ₁ a) := by
  have hd1 : 0 < φ₁ b - φ₁ a := sub_pos.mpr (hφ₁_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  have hd2 : 0 < φ₂ b - φ₂ a := sub_pos.mpr (hφ₂_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  let ψ₁ : ℝ → ℝ := fun x ↦ (φ₁ x - φ₁ a) / (φ₁ b - φ₁ a)
  let ψ₂ : ℝ → ℝ := fun x ↦ (φ₂ x - φ₂ a) / (φ₂ b - φ₂ a)
  have hψ₁_cont : ContinuousOn ψ₁ (Set.Icc a b) :=
    (hφ₁_cont.sub continuousOn_const).div_const _
  have hψ₂_cont : ContinuousOn ψ₂ (Set.Icc a b) :=
    (hφ₂_cont.sub continuousOn_const).div_const _
  have hψ₁_mono : StrictMonoOn ψ₁ (Set.Icc a b) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_right (sub_lt_sub_right (hφ₁_mono hx hy hxy) _) hd1
  have hψ₂_mono : StrictMonoOn ψ₂ (Set.Icc a b) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_right (sub_lt_sub_right (hφ₂_mono hx hy hxy) _) hd2
  have hψ₁_mid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ψ₁ (M x y) = (ψ₁ x + ψ₁ y) / 2 := by
    intro x hx y hy
    dsimp [ψ₁]
    rw [hφ₁_mid x hx y hy]
    ring
  have hψ₂_mid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ψ₂ (M x y) = (ψ₂ x + ψ₂ y) / 2 := by
    intro x hx y hy
    dsimp [ψ₂]
    rw [hφ₂_mid x hx y hy]
    ring
  have ha_eq : ψ₁ a = ψ₂ a := by simp [ψ₁, ψ₂]
  have hb_eq : ψ₁ b = ψ₂ b := by
    dsimp [ψ₁, ψ₂]
    rw [div_self hd1.ne', div_self hd2.ne']
  exact fun x hx ↦ (wqm_midpoint_eq_of_endpoints hI hM_mono hM_idem ha hb hab hψ₁_cont hψ₁_mono
    hψ₁_mid hψ₂_cont hψ₂_mono hψ₂_mid ha_eq hb_eq x hx).symm

/-- Normalized local generator on `[a, b]` calibrated to value `0` at `x₀` and `1` at `x₁`. -/
noncomputable def wqmNormGen (M : ℝ → ℝ → ℝ) (x₀ x₁ a b x : ℝ) : ℝ :=
  (wqmLocalGen M a b x - wqmLocalGen M a b x₀) / (wqmLocalGen M a b x₁ - wqmLocalGen M a b x₀)

/-- Definitional expansion of `MeasureTheory.wqmNormGen`. -/
theorem wqmNormGen_def (M : ℝ → ℝ → ℝ) (x₀ x₁ a b x : ℝ) :
    wqmNormGen M x₀ x₁ a b x =
      (wqmLocalGen M a b x - wqmLocalGen M a b x₀) /
        (wqmLocalGen M a b x₁ - wqmLocalGen M a b x₀) :=
  rfl

/-- Evaluation of `wqmNormGen` at the left calibration point `x₀`. -/
@[simp]
theorem wqmNormGen_left (M : ℝ → ℝ → ℝ) (x₀ x₁ a b : ℝ) :
    wqmNormGen M x₀ x₁ a b x₀ = 0 := by
  simp [wqmNormGen]

/-- Compatibility of `wqmNormGen` across nested compact subintervals `[a, b] ⊆ [a', b']`
containing `[x₀, x₁]`. -/
lemma wqmNormGen_compat {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {a' a x₀ x₁ b b' : ℝ} (ha' : a' ∈ I) (hb' : b' ∈ I)
    (haa : a' ≤ a) (hax : a ≤ x₀) (hx01 : x₀ < x₁) (hxb : x₁ ≤ b) (hbb : b ≤ b')
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    wqmNormGen M x₀ x₁ a' b' x = wqmNormGen M x₀ x₁ a b x := by
  have hsub' : Set.Icc a' b' ⊆ I := hI.ordConnected.out ha' hb'
  have ha : a ∈ I := hsub' ⟨haa, hax.trans (hx01.le.trans (hxb.trans hbb))⟩
  have hb : b ∈ I := hsub' ⟨haa.trans (hax.trans (hx01.le.trans hxb)), hbb⟩
  have hab : a < b := hax.trans_lt (hx01.trans_le hxb)
  have hab' : a' < b' := haa.trans_lt (hab.trans_le hbb)
  have hIcc_sub : Set.Icc a b ⊆ Set.Icc a' b' := Set.Icc_subset_Icc haa hbb
  have h_aff := wqm_midpoint_affine hI hM_mono hM_idem ha hb hab
    ((wqmLocalGen_continuousOn hI hM_cont hM_mono hM_idem ha' hb' hab').mono hIcc_sub)
    ((wqmLocalGen_strictMonoOn hI hM_cont hM_mono hM_idem ha' hb' hab').mono hIcc_sub)
    (fun u hu v hv ↦
      wqmLocalGen_mid hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha' hb' hab'
        (hIcc_sub hu) (hIcc_sub hv))
    (wqmLocalGen_continuousOn hI hM_cont hM_mono hM_idem ha hb hab)
    (wqmLocalGen_strictMonoOn hI hM_cont hM_mono hM_idem ha hb hab)
    (fun u hu v hv ↦
      wqmLocalGen_mid hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hab hu hv)
  let g := wqmLocalGen M a b
  let g' := wqmLocalGen M a' b'
  have hga_lt : g a < g b :=
    wqmLocalGen_strictMonoOn hI hM_cont hM_mono hM_idem ha hb hab ⟨le_rfl, hab.le⟩
      ⟨hab.le, le_rfl⟩ hab
  have hg'a_lt : g' a < g' b :=
    wqmLocalGen_strictMonoOn hI hM_cont hM_mono hM_idem ha' hb' hab'
      (hIcc_sub ⟨le_rfl, hab.le⟩) (hIcc_sub ⟨hab.le, le_rfl⟩) hab
  set α : ℝ := (g' b - g' a) / (g b - g a)
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hg'a_lt) (sub_pos.mpr hga_lt)
  have hg_ne : g b - g a ≠ 0 := (sub_pos.mpr hga_lt).ne'
  have h_eq_aff : ∀ y ∈ Set.Icc a b, g' y = α * (g y - g a) + g' a := by
    intro y hy
    have hy' := h_aff y hy
    change (g y - g a) / (g b - g a) = (g' y - g' a) / (g' b - g' a) at hy'
    rw [div_eq_div_iff hg_ne (sub_pos.mpr hg'a_lt).ne'] at hy'
    have hsub : g' y - g' a = α * (g y - g a) := by
      dsimp [α]
      rw [div_mul_eq_mul_div, eq_div_iff hg_ne]
      linarith
    linarith
  have hx0_mem : x₀ ∈ Set.Icc a b := ⟨hax, hx01.le.trans hxb⟩
  have hx1_mem : x₁ ∈ Set.Icc a b := ⟨hax.trans hx01.le, hxb⟩
  dsimp [wqmNormGen]
  change (g' x - g' x₀) / (g' x₁ - g' x₀) = (g x - g x₀) / (g x₁ - g x₀)
  rw [h_eq_aff x hx, h_eq_aff x₀ hx0_mem, h_eq_aff x₁ hx1_mem]
  have hnum : α * (g x - g a) + g' a - (α * (g x₀ - g a) + g' a) = α * (g x - g x₀) := by ring
  have hden : α * (g x₁ - g a) + g' a - (α * (g x₀ - g a) + g' a) = α * (g x₁ - g x₀) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hα_pos.ne']

/-- Glued global continuous midpoint generator on a nondegenerate convex set `I ⊆ ℝ`, normalized
at calibration points `x₀ < x₁`. -/
noncomputable def wqmGlobalMidGen (M : ℝ → ℝ → ℝ) (x₀ x₁ x : ℝ) : ℝ :=
  wqmNormGen M x₀ x₁ (min x x₀) (max x x₁) x

/-- Definitional expansion of `MeasureTheory.wqmGlobalMidGen`. -/
theorem wqmGlobalMidGen_def (M : ℝ → ℝ → ℝ) (x₀ x₁ x : ℝ) :
    wqmGlobalMidGen M x₀ x₁ x = wqmNormGen M x₀ x₁ (min x x₀) (max x x₁) x :=
  rfl

/-- Evaluation of `wqmGlobalMidGen` at the left calibration point `x₀`. -/
@[simp]
theorem wqmGlobalMidGen_left (M : ℝ → ℝ → ℝ) (x₀ x₁ : ℝ) :
    wqmGlobalMidGen M x₀ x₁ x₀ = 0 := by
  simp [wqmGlobalMidGen]

/-- On any compact interval `[a, b] ⊆ I` containing `[x₀, x₁]`, `wqmGlobalMidGen` agrees with
the normalized local generator `wqmNormGen M x₀ x₁ a b`. -/
lemma wqmGlobalMidGen_eq_normGen {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {a x₀ x₁ b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hax : a ≤ x₀) (hx01 : x₀ < x₁) (hxb : x₁ ≤ b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    wqmGlobalMidGen M x₀ x₁ x = wqmNormGen M x₀ x₁ a b x :=
  (wqmNormGen_compat hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb
    (le_min hx.1 hax) (min_le_right x x₀) hx01 (le_max_right x x₁) (max_le hx.2 hxb)
    ⟨min_le_left x x₀, le_max_left x x₁⟩).symm

/-- `wqmGlobalMidGen M x₀ x₁` is strictly increasing on `I`. -/
lemma wqmGlobalMidGen_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ I) (hx₁ : x₁ ∈ I) (hx01 : x₀ < x₁) :
    StrictMonoOn (wqmGlobalMidGen M x₀ x₁) I := by
  intro x hx y hy hxy
  set a : ℝ := min x x₀
  set b : ℝ := max y x₁
  have ha : a ∈ I := by
    dsimp [a]
    rcases min_cases x x₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  have hb : b ∈ I := by
    dsimp [b]
    rcases max_cases y x₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  have hax : a ≤ x₀ := min_le_right x x₀
  have hxb : x₁ ≤ b := le_max_right y x₁
  have hab : a < b := hax.trans_lt (hx01.trans_le hxb)
  have hx_mem : x ∈ Set.Icc a b := ⟨min_le_left x x₀, hxy.le.trans (le_max_left y x₁)⟩
  have hy_mem : y ∈ Set.Icc a b := ⟨(min_le_left x x₀).trans hxy.le, le_max_left y x₁⟩
  rw [wqmGlobalMidGen_eq_normGen hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hax hx01 hxb
      hx_mem,
    wqmGlobalMidGen_eq_normGen hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hax hx01 hxb
      hy_mem]
  have hden : 0 < wqmLocalGen M a b x₁ - wqmLocalGen M a b x₀ := sub_pos.mpr
    (wqmLocalGen_strictMonoOn hI hM_cont hM_mono hM_idem ha hb hab
      ⟨hax, hx01.le.trans hxb⟩ ⟨hax.trans hx01.le, hxb⟩ hx01)
  exact div_lt_div_of_pos_right (sub_lt_sub_right
    (wqmLocalGen_strictMonoOn hI hM_cont hM_mono hM_idem ha hb hab hx_mem hy_mem hxy) _) hden

private lemma wqmNormGen_continuousOn {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    {a x₀ x₁ b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hax : a ≤ x₀) (hx01 : x₀ < x₁) (hxb : x₁ ≤ b) :
    ContinuousOn (wqmNormGen M x₀ x₁ a b) (Set.Icc a b) :=
  ((wqmLocalGen_continuousOn hI hM_cont hM_mono hM_idem ha hb
    (hax.trans_lt (hx01.trans_le hxb))).sub continuousOn_const).div_const _

/-- `wqmGlobalMidGen M x₀ x₁` is continuous on `I`. -/
lemma wqmGlobalMidGen_continuousOn {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ I) (hx₁ : x₁ ∈ I) (hx01 : x₀ < x₁) :
    ContinuousOn (wqmGlobalMidGen M x₀ x₁) I := by
  intro x hx
  by_cases hleft : ∃ l ∈ I, l < x
  · by_cases hright : ∃ r ∈ I, x < r
    · obtain ⟨l, hl, hlx⟩ := hleft
      obtain ⟨r, hr, hxr⟩ := hright
      set a : ℝ := min l x₀
      set b : ℝ := max r x₁
      have ha : a ∈ I := by
        dsimp [a]
        rcases min_cases l x₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
      have hb : b ∈ I := by
        dsimp [b]
        rcases max_cases r x₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
      have hax : a ≤ x₀ := min_le_right l x₀
      have hxb : x₁ ≤ b := le_max_right r x₁
      have h_nhds : Set.Icc a b ∈ 𝓝 x :=
        mem_nhds_iff.mpr ⟨Set.Ioo l r, fun y hy ↦ ⟨(min_le_left l x₀).trans hy.1.le,
          hy.2.le.trans (le_max_left r x₁)⟩, isOpen_Ioo, ⟨hlx, hxr⟩⟩
      have h_eq : wqmGlobalMidGen M x₀ x₁ =ᶠ[𝓝 x] wqmNormGen M x₀ x₁ a b :=
        Filter.eventuallyEq_of_mem h_nhds fun y hy ↦
          wqmGlobalMidGen_eq_normGen hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hax hx01
            hxb hy
      have h_cont_at : ContinuousAt (wqmNormGen M x₀ x₁ a b) x :=
        (wqmNormGen_continuousOn hI hM_cont hM_mono hM_idem ha hb hax hx01 hxb).continuousAt h_nhds
      exact (h_cont_at.congr h_eq.symm).continuousWithinAt
    · push Not at hright
      have hx1x : x₁ ≤ x := hright x₁ hx₁
      have hx0x : x₀ < x := hx01.trans_le hx1x
      have h_sub : I ∩ Set.Ioi x₀ ⊆ Set.Icc x₀ x := fun y ⟨hyI, hy0⟩ ↦ ⟨hy0.le, hright y hyI⟩
      have h_eq : Set.EqOn (wqmGlobalMidGen M x₀ x₁) (wqmNormGen M x₀ x₁ x₀ x) (I ∩ Set.Ioi x₀) :=
        fun y hy ↦ wqmGlobalMidGen_eq_normGen hI hM_cont hM_mono hM_idem hM_symm hM_bisymm
          hx₀ hx le_rfl hx01 hx1x (h_sub hy)
      have h_cwa : ContinuousWithinAt (wqmNormGen M x₀ x₁ x₀ x) (I ∩ Set.Ioi x₀) x :=
        ((wqmNormGen_continuousOn hI hM_cont hM_mono hM_idem hx₀ hx le_rfl hx01 hx1x)
          x ⟨hx0x.le, le_rfl⟩).mono h_sub
      have h_cwa' : ContinuousWithinAt (wqmGlobalMidGen M x₀ x₁) (I ∩ Set.Ioi x₀) x :=
        h_cwa.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin h_eq)
          (h_eq ⟨hx, hx0x⟩)
      exact (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx0x))).mp h_cwa'
  · push Not at hleft
    have hxx0 : x ≤ x₀ := hleft x₀ hx₀
    have hxx1 : x < x₁ := hxx0.trans_lt hx01
    have h_sub : I ∩ Set.Iio x₁ ⊆ Set.Icc x x₁ := fun y ⟨hyI, hy1⟩ ↦ ⟨hleft y hyI, hy1.le⟩
    have h_eq : Set.EqOn (wqmGlobalMidGen M x₀ x₁) (wqmNormGen M x₀ x₁ x x₁) (I ∩ Set.Iio x₁) :=
      fun y hy ↦ wqmGlobalMidGen_eq_normGen hI hM_cont hM_mono hM_idem hM_symm hM_bisymm
        hx hx₁ hxx0 hx01 le_rfl (h_sub hy)
    have h_cwa : ContinuousWithinAt (wqmNormGen M x₀ x₁ x x₁) (I ∩ Set.Iio x₁) x :=
      ((wqmNormGen_continuousOn hI hM_cont hM_mono hM_idem hx hx₁ hxx0 hx01 le_rfl)
        x ⟨le_rfl, hxx1.le⟩).mono h_sub
    have h_cwa' : ContinuousWithinAt (wqmGlobalMidGen M x₀ x₁) (I ∩ Set.Iio x₁) x :=
      h_cwa.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin h_eq)
        (h_eq ⟨hx, hxx1⟩)
    exact (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxx1))).mp h_cwa'

/-- `wqmGlobalMidGen M x₀ x₁` satisfies the midpoint equation `φ (M x y) = (φ x + φ y) / 2` on `I`.
-/
lemma wqmGlobalMidGen_mid {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ I) (hx₁ : x₁ ∈ I) (hx01 : x₀ < x₁)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    wqmGlobalMidGen M x₀ x₁ (M x y) =
      (wqmGlobalMidGen M x₀ x₁ x + wqmGlobalMidGen M x₀ x₁ y) / 2 := by
  set a : ℝ := min (min x y) x₀
  set b : ℝ := max (max x y) x₁
  have ha : a ∈ I := by
    dsimp [a]
    rcases min_cases (min x y) x₀ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; rcases min_cases x y with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> assumption
    · rw [h]; exact hx₀
  have hb : b ∈ I := by
    dsimp [b]
    rcases max_cases (max x y) x₁ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; rcases max_cases x y with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> assumption
    · rw [h]; exact hx₁
  have hax : a ≤ x₀ := min_le_right _ x₀
  have hxb : x₁ ≤ b := le_max_right _ x₁
  have hab : a < b := hax.trans_lt (hx01.trans_le hxb)
  have hx_mem : x ∈ Set.Icc a b :=
    ⟨(min_le_left _ x₀).trans (min_le_left x y), (le_max_left x y).trans (le_max_left _ x₁)⟩
  have hy_mem : y ∈ Set.Icc a b :=
    ⟨(min_le_left _ x₀).trans (min_le_right x y), (le_max_right x y).trans (le_max_left _ x₁)⟩
  have hM_mem : M x y ∈ Set.Icc a b := wqm_mid_mem_Icc hI hM_mono hM_idem ha hb hx_mem hy_mem
  rw [wqmGlobalMidGen_eq_normGen hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hax hx01 hxb
      hM_mem,
    wqmGlobalMidGen_eq_normGen hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hax hx01 hxb
      hx_mem,
    wqmGlobalMidGen_eq_normGen hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hax hx01 hxb
      hy_mem]
  have h_loc := wqmLocalGen_mid hI hM_cont hM_mono hM_idem hM_symm hM_bisymm ha hb hab hx_mem hy_mem
  simp only [wqmNormGen_def]
  rw [h_loc]
  ring

end LocalAndGlobalMidpointGenerator

end MeasureTheory
