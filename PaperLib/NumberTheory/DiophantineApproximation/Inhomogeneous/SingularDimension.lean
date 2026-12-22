module

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Dirichlet
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.CylinderProduct
import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.ConvergentMeasure
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff Dimension Lower Bounds for Inhomogeneously Singular Matrices

This module proves the multi-column singular block padding theorem,
the cylinder Hausdorff dimension lower bound
$\dim_{\mathrm{H}} \mathbf{Sing}_{m,1}^{\bm{\gamma}}(n\kappa) + m(n - 1) \le
\dim_{\mathrm{H}} \mathbf{Sing}_{m,n}^{\bm{\gamma}}(\kappa)$, and Schleischitz's Hausdorff
dimension lower bounds for inhomogeneously $\kappa$-singular vectors and matrices:
$\dim_{\mathrm{H}} \mathbf{Sing}_{m,1}^{\bm{\gamma}}(\kappa) \ge
m \left(\frac{m - \kappa}{m + \kappa}\right)^2$ for $0 \le \kappa < m$ and
$\dim_{\mathrm{H}} \mathbf{Sing}_{m,n}^{\bm{\gamma}}(\kappa) \ge
m(n - 1) + m \left(\frac{m - n\kappa}{m + n\kappa}\right)^2$ for $0 \le \kappa < m / n$.

## Main declarations

- `DiophantineApproximation.nonempty_inhomSingularMat_col`: nonemptiness of
  $\mathbf{Sing}_{m,1}^{\bm{\gamma}}(\kappa)$.
- `DiophantineApproximation.padFirstColSing_mem_inhomSingularMat`: horizontal block padding from
  $\mathbf{Sing}_{m,1}^{\bm{\gamma}}(n\kappa) \times [0, 1)^{m \times (n-1)}$ into
  $\mathbf{Sing}_{m,n}^{\bm{\gamma}}(\kappa)$.
- `DiophantineApproximation.dimH_inhomSingularMat_add_le`: cylinder Hausdorff dimension lower
  bound $\dim_{\mathrm{H}} \mathbf{Sing}_{m,1}^{\bm{\gamma}}(n\kappa) + m(n - 1) \le
  \dim_{\mathrm{H}} \mathbf{Sing}_{m,n}^{\bm{\gamma}}(\kappa)$.
- `DiophantineApproximation.le_dimH_inhomSingularMat_col`: Schleischitz's Hausdorff dimension
  lower bound for inhomogeneously $\kappa$-singular column vectors ($0 \le \kappa < m$).
- `DiophantineApproximation.le_dimH_inhomSingularMat`: multi-column Hausdorff dimension lower
  bound for inhomogeneously $\kappa$-singular $m \times n$ matrices ($0 \le \kappa < m / n$).

## References

* Bing Li, Bo Wang, *Ramírez's problems and fibers on well approximable set of systems of affine
  forms*, arXiv:2504.02583 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set TauCeti
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise DiophantineApproximation

namespace DiophantineApproximation

/-! ### Multi-Column Singular Block Padding and Cylinder Hausdorff Dimension Bound -/

/-- For every $m \ge 1$, $\bm{\gamma} \in [0, 1)^m$, and $\kappa \in \mathbb{R}$, the column matrix
$v_i = \gamma_i$ witnesses nonemptiness of $\mathbf{Sing}_{m,1}^{\bm{\gamma}}(\kappa)$. -/
theorem nonempty_inhomSingularMat_col {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    (hγ : γ ∈ unitCubeVec m) (κ : ℝ) : (inhomSingularMat m 1 γ κ).Nonempty := by
  let v₀ : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ γ i
  refine ⟨v₀, mem_inhomSingularMat.mpr fun ε hε ↦ ⟨fun i _ ↦ mem_unitCubeVec.mp hγ i, hγ, ?_⟩⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT1
  let q : Fin 1 → ℤ := fun _ ↦ 1
  have hnorm : intVecSupNorm q = 1 := by simp [intVecSupNorm_def, q]
  have hd0 : distIntVec (affineResidual v₀ γ q) = 0 := by
    have hres : affineResidual v₀ γ q = 0 := by ext i; simp [affineResidual_apply, v₀, q]
    rw [hres, distIntVec_zero]
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT1
  refine ⟨q, by simp [hnorm], by simp [hnorm, hT1], ?_⟩
  rw [hd0, zero_pow (by omega), dirichletPowerRate_apply]
  exact mul_pos hε (Real.rpow_pos_of_pos hTR (-κ))

/-- **Multi-column singular block padding**: if $n \ge 1$, $\kappa \ge 0$,
$\bm{v} \in \mathbf{Sing}_{m,1}^{\bm{\gamma}}(n\kappa)$, and $B \in [0, 1)^{m \times (n-1)}$, then
`DiophantineApproximation.padFirstColSing v B` belongs to
$\mathbf{Sing}_{m,n}^{\bm{\gamma}}(\kappa)$. -/
theorem padFirstColSing_mem_inhomSingularMat {m n : ℕ} (hn : 1 ≤ n)
    {γ : Fin m → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {v : Matrix (Fin m) (Fin 1) ℝ} (hv : v ∈ inhomSingularMat m 1 γ (n * κ))
    {B : Matrix (Fin m) (Fin (n - 1)) ℝ} (hB : B ∈ unitCubeMat m (n - 1)) :
    padFirstColSing v B ∈ inhomSingularMat m n γ κ := by
  classical
  have hv1 := mem_inhomSingularMat.mp hv 1 zero_lt_one
  rw [mem_inhomSingularMat]; intro ε hε
  refine ⟨padFirstColSing_mem_unitCubeMat hv1.1 hB, hv1.2.1, ?_⟩
  let ε' : ℝ := (2 : ℝ) ^ (-(n : ℝ) * κ) * ε
  obtain ⟨t₀, ht₀⟩ :=
    Filter.eventually_atTop.mp (mem_inhomSingularMat.mp hv ε' (by dsimp [ε']; positivity)).2.2
  filter_upwards [Filter.eventually_ge_atTop ((max t₀ 1) ^ n)] with T hT_ge
  have hex_root : ∃ s : ℕ, T < (s + 1) ^ n :=
    ⟨T, (Nat.lt_succ_self T).trans_le (Nat.le_self_pow (by omega) (T + 1))⟩
  let t : ℕ := Nat.find hex_root
  have ht_ge : max t₀ 1 ≤ t := by
    by_contra hlt
    have hle : (t + 1) ^ n ≤ (max t₀ 1) ^ n := Nat.pow_le_pow_left (by omega) n
    have hgt : T < (t + 1) ^ n := Nat.find_spec hex_root
    omega
  have ht1 : 1 ≤ t := (le_max_right t₀ 1).trans ht_ge
  have ht_pow_le : t ^ n ≤ T := by
    have hnot : ¬ T < ((t - 1) + 1) ^ n := Nat.find_min hex_root (by omega : t - 1 < t)
    rw [Nat.sub_add_cancel ht1] at hnot; exact not_lt.mp hnot
  have hT_lt_pow : T ≤ (2 * t) ^ n :=
    (Nat.find_spec hex_root).le.trans (Nat.pow_le_pow_left (by omega) n)
  obtain ⟨q₁, hq₁_1, hq₁_t, hd₁⟩ := ht₀ t ((le_max_left t₀ 1).trans ht_ge)
  simp only [pow_one] at hq₁_1 hq₁_t
  let q : Fin n → ℤ := fun j ↦ if j.val = 0 then q₁ 0 else 0
  have hq_norm : intVecSupNorm q = intVecSupNorm q₁ := by
    apply le_antisymm
    · rw [intVecSupNorm_le_iff]; intro j; dsimp [q]; split_ifs
      · exact natAbs_le_intVecSupNorm q₁ 0
      · simp
    · rw [intVecSupNorm_le_iff]; intro i; fin_cases i
      simpa [q] using natAbs_le_intVecSupNorm q ⟨0, hn⟩
  have hres : affineResidual (padFirstColSing v B) γ q = affineResidual v γ q₁ := by
    ext i; simp only [affineResidual_apply]; congr 1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Fin.sum_univ_succ]; simp [padFirstColSing_def, q]
  refine ⟨q, hq_norm.symm ▸ Nat.one_le_pow n _ hq₁_1,
    hq_norm.symm ▸ (Nat.pow_le_pow_left hq₁_t n).trans ht_pow_le, ?_⟩
  rw [hres]; refine hd₁.trans_le ?_; simp only [dirichletPowerRate_apply]
  have htR : (0 : ℝ) < t := by exact_mod_cast ht1
  have hTR : (0 : ℝ) < T := by
    exact_mod_cast (Nat.pow_pos (by omega : 0 < max t₀ 1)).trans_le hT_ge
  have hT_le_2t : (T : ℝ) ≤ (2 * (t : ℝ)) ^ n := by exact_mod_cast hT_lt_pow
  have hrpow : (2 : ℝ) ^ (-(n : ℝ) * κ) * (t : ℝ) ^ (-(n * κ)) ≤ (T : ℝ) ^ (-κ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hTR hT_le_2t (neg_nonpos.mpr hκ)
    have h2 : ((2 * (t : ℝ)) ^ n) ^ (-κ) =
        (2 : ℝ) ^ (-(n : ℝ) * κ) * (t : ℝ) ^ (-(n * κ)) := by
      rw [← Real.rpow_natCast (2 * (t : ℝ)) n, ← Real.rpow_mul (by positivity),
        Real.mul_rpow zero_le_two htR.le]
      congr 1 <;> congr 1 <;> ring
    rwa [h2] at h1
  calc ε' * (t : ℝ) ^ (-(n * κ))
      = ε * ((2 : ℝ) ^ (-(n : ℝ) * κ) * (t : ℝ) ^ (-(n * κ))) := by dsimp [ε']; ring
    _ ≤ ε * (T : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_left hrpow hε.le

private lemma dimH_add_one_le_prod_Ioo {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} (hS : S.Nonempty) :
    dimH S + 1 ≤ dimH (WithLp.toLp 2 '' (S ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  let Z : Set (WithLp 2 (X × ℝ)) := WithLp.toLp 2 '' (S ×ˢ Set.Ioo (0 : ℝ) 1)
  have hhalf : ∀ s : ℝ, (1 / 2 : ℝ≥0∞) * μH[s] S ≤ μH[s + 1] Z := fun s ↦ by
    simpa [sub_zero, ENNReal.ofReal_one, one_div] using
      MeasureTheory.ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Ioo s S 0 1
  have h1_le : 1 ≤ dimH Z := by
    obtain ⟨x₀, hx₀⟩ := hS
    have h0_pos : 1 ≤ μH[(0 : ℝ)] S := by
      calc (1 : ℝ≥0∞) = count ({x₀} : Set X) := by simp
        _ = μH[(0 : ℝ)] ({x₀} : Set X) := by rw [hausdorffMeasure_zero_eq_count]
        _ ≤ μH[(0 : ℝ)] S := measure_mono (Set.singleton_subset_iff.mpr hx₀)
    have hZ_pos : μH[(1 : ℝ≥0)] Z ≠ 0 := by
      have hle := hhalf 0; rw [zero_add] at hle
      exact ((ENNReal.mul_pos (by simp) (zero_lt_one.trans_le h0_pos).ne').trans_le hle).ne'
    simpa using le_dimH_of_hausdorffMeasure_ne_zero hZ_pos
  by_contra hlt; push Not at hlt
  let d : ℝ≥0∞ := dimH Z - 1
  have hd_add : d + 1 = dimH Z := tsub_add_cancel_of_le h1_le
  have hd_lt : d < dimH S :=
    (ENNReal.add_lt_add_iff_right ENNReal.one_ne_top).mp (hd_add.symm ▸ hlt)
  obtain ⟨u, hdu, huS⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd_lt
  have hu_top : μH[(u : ℝ)] S = ⊤ := hausdorffMeasure_of_lt_dimH huS
  have hZ_top : μH[((u + 1 : ℝ≥0) : ℝ)] Z = ⊤ := by
    apply top_unique
    have hle := hhalf (u : ℝ); rw [hu_top, ENNReal.mul_top (by simp)] at hle
    simpa [NNReal.coe_add, NNReal.coe_one] using hle
  have hu1_le : ((u + 1 : ℝ≥0) : ℝ≥0∞) ≤ dimH Z :=
    le_dimH_of_hausdorffMeasure_ne_zero (hZ_top.symm ▸ ENNReal.top_ne_zero)
  rw [ENNReal.coe_add, ENNReal.coe_one, ← hd_add,
    ENNReal.add_le_add_iff_right ENNReal.one_ne_top] at hu1_le
  exact hdu.not_ge hu1_le

private def IterLp (X : Type*) : ℕ → Type _
  | 0 => X
  | d + 1 => WithLp 2 (IterLp X d × ℝ)

private noncomputable instance instNormedAddCommGroupIterLp (X : Type*) [NormedAddCommGroup X] :
    ∀ d : ℕ, NormedAddCommGroup (IterLp X d)
  | 0 => inferInstanceAs (NormedAddCommGroup X)
  | d + 1 =>
      let _ := instNormedAddCommGroupIterLp X d
      inferInstanceAs (NormedAddCommGroup (WithLp 2 (IterLp X d × ℝ)))

private instance instMeasurableSpaceIterLp (X : Type*) [MeasurableSpace X] :
    ∀ d : ℕ, MeasurableSpace (IterLp X d)
  | 0 => inferInstanceAs (MeasurableSpace X)
  | d + 1 =>
      let _ := instMeasurableSpaceIterLp X d
      inferInstanceAs (MeasurableSpace (WithLp 2 (IterLp X d × ℝ)))

private instance instBorelSpaceIterLp (X : Type*) [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] : ∀ d : ℕ, BorelSpace (IterLp X d)
  | 0 => inferInstanceAs (BorelSpace X)
  | d + 1 =>
      let _ := instNormedAddCommGroupIterLp X d
      let _ := instMeasurableSpaceIterLp X d
      let _ := instBorelSpaceIterLp X d
      inferInstanceAs (BorelSpace (WithLp 2 (IterLp X d × ℝ)))

private def iterOpenCube (X : Type*) (S : Set X) : (d : ℕ) → Set (IterLp X d)
  | 0 => S
  | d + 1 => WithLp.toLp 2 '' (iterOpenCube X S d ×ˢ Set.Ioo (0 : ℝ) 1)

private lemma nonempty_iterOpenCube {X : Type*} {S : Set X} (hS : S.Nonempty) :
    ∀ d : ℕ, (iterOpenCube X S d).Nonempty
  | 0 => hS
  | d + 1 =>
      let ⟨p, hp⟩ := nonempty_iterOpenCube hS d
      ⟨WithLp.toLp 2 (p, 1 / 2), ⟨(p, 1 / 2), ⟨hp, by norm_num⟩, rfl⟩⟩

private lemma dimH_add_nat_le_iterOpenCube {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : S.Nonempty) :
    ∀ d : ℕ, dimH S + (d : ℝ≥0∞) ≤ dimH (iterOpenCube X S d)
  | 0 => by rw [Nat.cast_zero, add_zero]; exact le_rfl
  | d + 1 => by
      calc dimH S + ((d + 1 : ℕ) : ℝ≥0∞)
          = (dimH S + (d : ℝ≥0∞)) + 1 := by push_cast; rw [add_assoc]
        _ ≤ dimH (iterOpenCube X S d) + 1 := by gcongr; exact dimH_add_nat_le_iterOpenCube hS d
        _ ≤ dimH (iterOpenCube X S (d + 1)) :=
              dimH_add_one_le_prod_Ioo (nonempty_iterOpenCube hS d)

private noncomputable def iterBuild {X : Type*} (x : X) : (d : ℕ) → (Fin d → ℝ) → IterLp X d
  | 0, _ => x
  | d + 1, f => WithLp.toLp 2 (iterBuild x d (f ∘ Fin.castSucc), f (Fin.last d))

private lemma lipschitzWith_iterExtract {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedAddCommGroup Y] {g₀ : X → Y} (hg₀ : LipschitzWith 1 g₀) :
    ∀ (d : ℕ) {g : Fin d → X → ℝ}, (∀ r, LipschitzWith 1 (g r)) →
      LipschitzWith ((d + 1 : ℕ) : ℝ≥0) (fun a ↦ iterBuild (g₀ a) d (fun r ↦ g r a))
  | 0, _, _ => by rw [Nat.zero_add, Nat.cast_one]; exact hg₀
  | d + 1, g, hg => by
      have ih := lipschitzWith_iterExtract hg₀ d (g := fun r ↦ g r.castSucc) (fun r ↦ hg r.castSucc)
      refine LipschitzWith.of_dist_le_mul fun a₁ a₂ ↦ ?_
      let u : IterLp Y d :=
        iterBuild (g₀ a₁) d (fun r ↦ g r.castSucc a₁) -
          iterBuild (g₀ a₂) d (fun r ↦ g r.castSucc a₂)
      let v : ℝ := g (Fin.last d) a₁ - g (Fin.last d) a₂
      let w : WithLp 2 (IterLp Y d × ℝ) := WithLp.toLp 2 (u, v)
      have htri : ‖w‖ ≤ ‖u‖ + ‖v‖ := by
        have hsq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
        nlinarith [norm_nonneg w, norm_nonneg u, norm_nonneg v]
      have hu_le : ‖u‖ ≤ ((d + 1 : ℕ) : ℝ) * dist a₁ a₂ := by
        simpa [u, dist_eq_norm] using ih.dist_le_mul a₁ a₂
      have hv_le : ‖v‖ ≤ 1 * dist a₁ a₂ := by
        simpa [v, dist_eq_norm] using (hg (Fin.last d)).dist_le_mul a₁ a₂
      have hdist_eq : dist (iterBuild (g₀ a₁) (d + 1) (fun r ↦ g r a₁))
          (iterBuild (g₀ a₂) (d + 1) (fun r ↦ g r a₂)) = ‖w‖ := dist_eq_norm _ _
      calc dist (iterBuild (g₀ a₁) (d + 1) (fun r ↦ g r a₁))
              (iterBuild (g₀ a₂) (d + 1) (fun r ↦ g r a₂))
          = ‖w‖ := hdist_eq
        _ ≤ ‖u‖ + ‖v‖ := htri
        _ ≤ ((d + 1 : ℕ) : ℝ) * dist a₁ a₂ + 1 * dist a₁ a₂ := add_le_add hu_le hv_le
        _ = (((d + 2 : ℕ) : ℝ≥0) : ℝ) * dist a₁ a₂ := by push_cast; ring

/-- **Cylinder Hausdorff dimension lower bound for multi-column singular matrices**: for all
$m, n \ge 1$, $\bm{\gamma} \in [0, 1)^m$, and $\kappa \ge 0$,
$\dim_{\mathrm{H}} \mathbf{Sing}_{m,1}^{\bm{\gamma}}(n\kappa) + m(n - 1) \le
\dim_{\mathrm{H}} \mathbf{Sing}_{m,n}^{\bm{\gamma}}(\kappa)$. -/
theorem dimH_inhomSingularMat_add_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {γ : Fin m → ℝ} (hγ : γ ∈ unitCubeVec m) {κ : ℝ} (hκ : 0 ≤ κ) :
    dimH (inhomSingularMat m 1 γ (n * κ)) + (m * (n - 1) : ℝ≥0∞) ≤
      dimH (inhomSingularMat m n γ κ) := by
  let S := inhomSingularMat m 1 γ (n * κ)
  have hS_ne : S.Nonempty := nonempty_inhomSingularMat_col hm hγ (n * κ)
  let d : ℕ := m * (n - 1)
  let e : Fin d ≃ Fin m × Fin (n - 1) := finProdFinEquiv.symm
  let g₀ : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin 1) ℝ :=
    fun A ↦ Matrix.of fun i _ ↦ A i ⟨0, hn⟩
  let g : Fin d → Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun r A ↦ A (e r).1 ⟨(e r).2.val + 1, by omega⟩
  have hg₀_lip : LipschitzWith 1 g₀ := LipschitzWith.of_dist_le_mul fun A₁ A₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i _ ↦ ?_
    simpa [g₀] using Matrix.norm_apply_le_norm (A₁ - A₂) (i := i) (j := ⟨0, hn⟩)
  have hg_lip : ∀ r : Fin d, LipschitzWith 1 (g r) := fun r ↦
    LipschitzWith.of_dist_le_mul fun A₁ A₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      simpa [g] using
        Matrix.norm_apply_le_norm (A₁ - A₂) (i := (e r).1) (j := ⟨(e r).2.val + 1, by omega⟩)
  let proj : Matrix (Fin m) (Fin n) ℝ → IterLp (Matrix (Fin m) (Fin 1) ℝ) d :=
    fun A ↦ iterBuild (g₀ A) d (fun r ↦ g r A)
  have hproj_lip := lipschitzWith_iterExtract hg₀_lip d hg_lip
  have hsub : iterOpenCube (Matrix (Fin m) (Fin 1) ℝ) S d ⊆
      proj '' inhomSingularMat m n γ κ := by
    have hmid : ∀ (v : Matrix (Fin m) (Fin 1) ℝ), v ∈ S →
        ∀ (f : Fin d → ℝ), (∀ r, f r ∈ Set.Ioo (0 : ℝ) 1) →
          iterBuild v d f ∈ proj '' inhomSingularMat m n γ κ := fun v hv f hf ↦ by
      let B : Matrix (Fin m) (Fin (n - 1)) ℝ := Matrix.of fun i k ↦ f (e.symm (i, k))
      have hB : B ∈ unitCubeMat m (n - 1) := fun i k ↦ ⟨(hf _).1.le, (hf _).2⟩
      refine ⟨padFirstColSing v B, padFirstColSing_mem_inhomSingularMat hn hκ hv hB, ?_⟩
      have hv_eq : g₀ (padFirstColSing v B) = v := by
        ext i j; fin_cases j; simp [g₀, padFirstColSing_def]
      have hf_eq : (fun r ↦ g r (padFirstColSing v B)) = f := by ext r; simp [g, B]
      dsimp [proj]; rw [hv_eq, hf_eq]
    have hall : ∀ (k : ℕ) (p : IterLp (Matrix (Fin m) (Fin 1) ℝ) k),
        p ∈ iterOpenCube (Matrix (Fin m) (Fin 1) ℝ) S k →
        ∃ (v : Matrix (Fin m) (Fin 1) ℝ) (_ : v ∈ S) (f : Fin k → ℝ)
          (_ : ∀ r, f r ∈ Set.Ioo (0 : ℝ) 1), p = iterBuild v k f := by
      intro k; induction k with
      | zero => exact fun v hv ↦ ⟨v, hv, Fin.elim0, fun r ↦ Fin.elim0 r, rfl⟩
      | succ k ih =>
        rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
        obtain ⟨v, hv, f, hf, rfl⟩ := ih p hp
        let f' : Fin (k + 1) → ℝ := fun r ↦ if hr : r.val < k then f ⟨r.val, hr⟩ else t
        refine ⟨v, hv, f', fun r ↦ ?_, ?_⟩
        · dsimp [f']; split_ifs with hr
          · exact hf ⟨r.val, hr⟩
          · exact ht
        · dsimp [iterBuild]
          have hc : f' ∘ Fin.castSucc = f := funext fun i ↦ by simp [f', i.isLt]
          have hl : f' (Fin.last k) = t := by simp [f']
          rw [hc, hl]
    intro p hp; obtain ⟨v, hv, f, hf, rfl⟩ := hall d p hp; exact hmid v hv f hf
  calc dimH S + (m * (n - 1) : ℝ≥0∞)
      = dimH S + (d : ℝ≥0∞) := by push_cast [d]; rfl
    _ ≤ dimH (iterOpenCube (Matrix (Fin m) (Fin 1) ℝ) S d) := dimH_add_nat_le_iterOpenCube hS_ne d
    _ ≤ dimH (proj '' inhomSingularMat m n γ κ) := dimH_mono hsub
    _ ≤ dimH (inhomSingularMat m n γ κ) := hproj_lip.dimH_image_le _

/-! ### Schleischitz's Inhomogeneous Singular Vector and Matrix Dimension Lower Bounds -/

private noncomputable def colVecEquiv (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ ≃ₗᵢ[ℝ] (Fin m → ℝ) where
  toFun A i := A i 0
  invFun v := Matrix.of fun i _ ↦ v i
  left_inv A := by ext i j; fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' A := by
    change ‖fun i : Fin m ↦ A i 0‖ = ‖A‖
    rw [Matrix.norm_eq_sup_sup_nnNorm, Pi.norm_def]; simp

private structure SingCantor (m : ℕ) where
  hm : 1 ≤ m
  γ : Fin m → ℝ
  hγ : γ ∈ unitCubeVec m
  τ : ℝ
  hτ0 : 0 < τ
  hτ1 : τ < 1
  s : ℝ
  hs0 : 0 < s
  hs_lt : s < (m : ℝ) * ((1 - τ) / (1 + τ)) ^ 2
  δ : ℝ
  hδ0 : 0 < δ
  hδ_half : δ ≤ 1 / 2
  hη : 0 < (m : ℝ) * (1 - δ) - s * (2 / (1 - τ) - 1) * (1 + δ + 2 / (1 - τ) * τ)
  Q₀ : ℕ
  hQ₀_base : 4096 ≤ Q₀
  hQ₀_eta : (64 : ℝ) ^ m * (2 : ℝ) ^ s ≤
    (Q₀ : ℝ) ^ ((m : ℝ) * (1 - δ) - s * (2 / (1 - τ) - 1) * (1 + δ + 2 / (1 - τ) * τ))

private noncomputable def mkSingCantor {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    (hγ : γ ∈ unitCubeVec m) {τ s : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hs0 : 0 < s)
    (hs_lt : s < (m : ℝ) * ((1 - τ) / (1 + τ)) ^ 2) : SingCantor m := by
  let α : ℝ := 2 / (1 - τ)
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ1
  have h1pτ : 0 < 1 + τ := by linarith
  have hα_sub : α - 1 = (1 + τ) / (1 - τ) := by dsimp [α]; field_simp [h1mτ.ne']; ring
  have hα_prod : (α - 1) * (1 + α * τ) = ((1 + τ) / (1 - τ)) ^ 2 := by
    dsimp [α]; field_simp [h1mτ.ne']; ring
  have hΔ : 0 < (m : ℝ) - s * (α - 1) * (1 + α * τ) := by
    have h1 := mul_lt_mul_of_pos_right hs_lt (by positivity : 0 < ((1 + τ) / (1 - τ)) ^ 2)
    have hcancel : (m : ℝ) * ((1 - τ) / (1 + τ)) ^ 2 * ((1 + τ) / (1 - τ)) ^ 2 = (m : ℝ) := by
      field_simp [h1mτ.ne', h1pτ.ne']
    rw [hcancel] at h1; rw [mul_assoc, hα_prod]; linarith
  have hden : 0 < (m : ℝ) + s * (α - 1) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : 0 < α - 1 := by rw [hα_sub]; positivity
    positivity
  let δ : ℝ := min (1 / 2) (((m : ℝ) - s * (α - 1) * (1 + α * τ)) / (2 * ((m : ℝ) + s * (α - 1))))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hη : 0 < (m : ℝ) * (1 - δ) - s * (α - 1) * (1 + δ + α * τ) := by
    have hmul : δ * ((m : ℝ) + s * (α - 1)) ≤ ((m : ℝ) - s * (α - 1) * (1 + α * τ)) / 2 := by
      calc δ * ((m : ℝ) + s * (α - 1))
          ≤ (((m : ℝ) - s * (α - 1) * (1 + α * τ)) / (2 * ((m : ℝ) + s * (α - 1)))) *
              ((m : ℝ) + s * (α - 1)) := mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
        _ = ((m : ℝ) - s * (α - 1) * (1 + α * τ)) / 2 := by field_simp [hden.ne']
    linarith
  let η : ℝ := (m : ℝ) * (1 - δ) - s * (α - 1) * (1 + δ + α * τ)
  let A : ℝ := (64 : ℝ) ^ m * (2 : ℝ) ^ s
  let Q₀ : ℕ := max 4096 ⌈A ^ (1 / η)⌉₊
  have hQ₀_eta : A ≤ (Q₀ : ℝ) ^ η := by
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hle : A ^ (1 / η) ≤ (Q₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4096 ⌈A ^ (1 / η)⌉₊)
    calc A = (A ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one]
      _ ≤ (Q₀ : ℝ) ^ η := Real.rpow_le_rpow (Real.rpow_pos_of_pos hA_pos _).le hle hη.le
  exact ⟨hm, γ, hγ, τ, hτ0, hτ1, s, hs0, hs_lt, δ, hδ0, min_le_left _ _, hη, Q₀,
    le_max_left _ _, hQ₀_eta⟩

namespace SingCantor

variable {m : ℕ}

private noncomputable def α (T : SingCantor m) : ℝ := 2 / (1 - T.τ)

private noncomputable def η (T : SingCantor m) : ℝ :=
  (m : ℝ) * (1 - T.δ) - T.s * (T.α - 1) * (1 + T.δ + T.α * T.τ)

private lemma two_lt_α (T : SingCantor m) : 2 < T.α := by
  rw [α, lt_div_iff₀ (sub_pos.mpr T.hτ1)]; linarith [T.hτ0]

private lemma s_lt_m (T : SingCantor m) : T.s < (m : ℝ) := by
  have h1 : (1 - T.τ) / (1 + T.τ) < 1 :=
    (div_lt_one (by linarith [T.hτ0])).mpr (by linarith [T.hτ0])
  have h0 : 0 ≤ (1 - T.τ) / (1 + T.τ) := div_nonneg (sub_nonneg.mpr T.hτ1.le) (by linarith [T.hτ0])
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast T.hm
  have hsq : ((1 - T.τ) / (1 + T.τ)) ^ 2 < 1 := by nlinarith
  exact T.hs_lt.trans (mul_lt_of_lt_one_right hm_pos hsq)

private noncomputable def q (T : SingCantor m) : ℕ → ℕ
  | 0 => 1
  | 1 => T.Q₀
  | k + 2 => ⌊(T.q (k + 1) : ℝ) ^ T.α⌋₊

private noncomputable def r (T : SingCantor m) : ℕ → ℝ
  | 0 => 1 / 4
  | k + 1 => (1 / 4) * (T.q (k + 1) : ℝ) ^ (-(1 + T.δ)) * (T.q (k + 2) : ℝ) ^ (-T.τ)

private noncomputable def L (T : SingCantor m) : ℕ → ℕ
  | 0 => 1
  | k + 1 => ⌊(1 / 4 : ℝ) * (T.q (k + 1) : ℝ) * T.r k⌋₊

private lemma floor_rpow_step {n : ℕ} {a : ℝ} (hn : 4 ≤ n) (ha : 2 < a) :
    2 * n ≤ ⌊(n : ℝ) ^ a⌋₊ ∧ (1 / 2 : ℝ) * (n : ℝ) ^ a ≤ (⌊(n : ℝ) ^ a⌋₊ : ℝ) ∧
      (⌊(n : ℝ) ^ a⌋₊ : ℝ) ≤ (n : ℝ) ^ a := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow2 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) ha.le
  rw [Real.rpow_two] at hpow2
  have hfl_gt : (n : ℝ) ^ a - 1 < (⌊(n : ℝ) ^ a⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) ^ a)]
  have hhalf : (1 / 2 : ℝ) * (n : ℝ) ^ a ≤ (⌊(n : ℝ) ^ a⌋₊ : ℝ) := by nlinarith
  exact ⟨by exact_mod_cast (by nlinarith : (2 * (n : ℝ)) ≤ (⌊(n : ℝ) ^ a⌋₊ : ℝ)),
    hhalf, Nat.floor_le (by nlinarith)⟩

private lemma q_props (T : SingCantor m) : ∀ k : ℕ, 1 ≤ k →
    T.Q₀ ≤ T.q k ∧ 2 * T.q k ≤ T.q (k + 1) ∧
      (1 / 2 : ℝ) * (T.q k : ℝ) ^ T.α ≤ (T.q (k + 1) : ℝ) ∧
      (T.q (k + 1) : ℝ) ≤ (T.q k : ℝ) ^ T.α := by
  intro k hk; induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      have h := floor_rpow_step (le_trans (by omega) T.hQ₀_base) T.two_lt_α
      exact ⟨le_rfl, h.1, h.2.1, h.2.2⟩
    | succ i =>
      obtain ⟨hQ, h2, _, _⟩ := ih (by omega)
      have h2' : 2 * T.q (i + 1) ≤ T.q (i + 2) := h2
      have hQ' : T.Q₀ ≤ T.q (i + 2) := hQ.trans (by omega)
      have h := floor_rpow_step ((le_trans (by omega) T.hQ₀_base).trans hQ') T.two_lt_α
      exact ⟨hQ', h.1, h.2.1, h.2.2⟩

private lemma two_mul_q_le (T : SingCantor m) (k : ℕ) : 2 * T.q k ≤ T.q (k + 1) := by
  cases k with
  | zero => have := T.hQ₀_base; dsimp [q]; omega
  | succ j => exact (T.q_props (j + 1) (by omega)).2.1

private lemma two_pow_le_q (T : SingCantor m) : ∀ k : ℕ, 2 ^ k ≤ T.q k
  | 0 => le_rfl
  | k + 1 => (show 2 ^ (k + 1) = 2 * 2 ^ k by ring) ▸
      (Nat.mul_le_mul_left 2 (T.two_pow_le_q k)).trans (T.two_mul_q_le k)

private lemma q_pos (T : SingCantor m) (k : ℕ) : (0 : ℝ) < T.q k := by
  exact_mod_cast Nat.one_le_two_pow.trans (T.two_pow_le_q k)

private lemma q_mono (T : SingCantor m) : Monotone T.q :=
  monotone_nat_of_le_succ fun k ↦ by have := T.two_mul_q_le k; omega

private lemma r_pos (T : SingCantor m) (k : ℕ) : 0 < T.r k := by
  cases k with
  | zero => dsimp [r]; positivity
  | succ j =>
    exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (T.q_pos _) _))
      (Real.rpow_pos_of_pos (T.q_pos _) _)

private lemma q_mul_r_succ (T : SingCantor m) (j : ℕ) :
    (T.q (j + 1) : ℝ) * T.r (j + 1) =
      (1 / 4 : ℝ) * (T.q (j + 1) : ℝ) ^ (-T.δ) * (T.q (j + 2) : ℝ) ^ (-T.τ) := by
  have hmul : (T.q (j + 1) : ℝ) * (T.q (j + 1) : ℝ) ^ (-(1 + T.δ)) =
      (T.q (j + 1) : ℝ) ^ (-T.δ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (T.q (j + 1) : ℝ)]
    rw [← Real.rpow_add (T.q_pos (j + 1))]; ring_nf
  dsimp [r]; linear_combination (1 / 4 : ℝ) * (T.q (j + 2) : ℝ) ^ (-T.τ) * hmul

private lemma q_mul_r_le (T : SingCantor m) (k : ℕ) : (T.q k : ℝ) * T.r k ≤ 1 / 4 := by
  cases k with
  | zero => simp [q, r]
  | succ j =>
    have hq1 : (1 : ℝ) ≤ T.q (j + 1) := by
      exact_mod_cast Nat.one_le_two_pow.trans (T.two_pow_le_q (j + 1))
    have hq2 : (1 : ℝ) ≤ T.q (j + 2) := by
      exact_mod_cast Nat.one_le_two_pow.trans (T.two_pow_le_q (j + 2))
    rw [T.q_mul_r_succ j]
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (neg_nonpos.mpr T.hδ0.le)
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos hq2 (neg_nonpos.mpr T.hτ0.le)
    calc (1 / 4 : ℝ) * (T.q (j + 1) : ℝ) ^ (-T.δ) * (T.q (j + 2) : ℝ) ^ (-T.τ)
        ≤ (1 / 4 : ℝ) * 1 * 1 := by gcongr
      _ = 1 / 4 := by ring

private lemma r_bounds (T : SingCantor m) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) * (T.q k : ℝ) ^ (-(1 + T.δ + T.α * T.τ)) ≤ T.r k ∧
      T.r k ≤ (1 / 2 : ℝ) * (T.q k : ℝ) ^ (-(1 + T.δ + T.α * T.τ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨_, _, hlow, hhi⟩ := T.q_props (j + 1) (by omega)
  have hqpos := T.q_pos (j + 1)
  have h1 : (T.q (j + 1) : ℝ) ^ (-T.α * T.τ) ≤ (T.q (j + 2) : ℝ) ^ (-T.τ) := by
    have h := Real.rpow_le_rpow_of_nonpos (T.q_pos _) hhi (neg_nonpos.mpr T.hτ0.le)
    rwa [← Real.rpow_mul hqpos.le, show T.α * -T.τ = -T.α * T.τ by ring] at h
  have h2 : (T.q (j + 2) : ℝ) ^ (-T.τ) ≤ 2 * (T.q (j + 1) : ℝ) ^ (-T.α * T.τ) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hlow (neg_nonpos.mpr T.hτ0.le)
    rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hqpos _).le,
      ← Real.rpow_mul hqpos.le, show T.α * -T.τ = -T.α * T.τ by ring] at h
    have h2τ : (1 / 2 : ℝ) ^ (-T.τ) ≤ 2 := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two T.hτ1.le).trans (by rw [Real.rpow_one])
    exact h.trans (mul_le_mul_of_nonneg_right h2τ (Real.rpow_pos_of_pos hqpos _).le)
  have hexp : (T.q (j + 1) : ℝ) ^ (-(1 + T.δ)) * (T.q (j + 1) : ℝ) ^ (-T.α * T.τ) =
      (T.q (j + 1) : ℝ) ^ (-(1 + T.δ + T.α * T.τ)) := by rw [← Real.rpow_add hqpos]; ring_nf
  dsimp [r]; constructor
  · rw [← hexp, mul_assoc]; gcongr
  · calc (1 / 4 : ℝ) * (T.q (j + 1) : ℝ) ^ (-(1 + T.δ)) * (T.q (j + 2) : ℝ) ^ (-T.τ)
        ≤ (1 / 4 : ℝ) * (T.q (j + 1) : ℝ) ^ (-(1 + T.δ)) *
            (2 * (T.q (j + 1) : ℝ) ^ (-T.α * T.τ)) := by gcongr
      _ = (1 / 2 : ℝ) * (T.q (j + 1) : ℝ) ^ (-(1 + T.δ + T.α * T.τ)) := by rw [← hexp]; ring

private lemma r_tendsto_zero (T : SingCantor m) : Tendsto T.r atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 4 : ℝ)
  refine squeeze_zero (fun k ↦ (T.r_pos k).le) (fun k ↦ ?_) hlim
  have hinv : (T.q k : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by simpa using (Nat.cast_le (α := ℝ).mpr (T.two_pow_le_q k)))
  calc T.r k = (T.q k : ℝ)⁻¹ * ((T.q k : ℝ) * T.r k) := by field_simp [(T.q_pos k).ne']
    _ ≤ (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) :=
        mul_le_mul hinv (T.q_mul_r_le k) (mul_nonneg (T.q_pos k).le (T.r_pos k).le) (by positivity)
    _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring

private lemma two_le_quarter_q_mul_r (T : SingCantor m) (k : ℕ) :
    2 ≤ (1 / 4 : ℝ) * (T.q (k + 1) : ℝ) * T.r k := by
  cases k with
  | zero =>
    have hQ : (4096 : ℝ) ≤ T.Q₀ := by exact_mod_cast T.hQ₀_base
    change (2 : ℝ) ≤ (1 / 4 : ℝ) * (T.Q₀ : ℝ) * (1 / 4)
    linarith
  | succ j =>
    obtain ⟨hQ, _, hlow, _⟩ := T.q_props (j + 1) (by omega)
    have hrb := (T.r_bounds (k := j + 1) (by omega)).1
    have hqpos := T.q_pos (j + 1)
    have hexp : T.α + -(1 + T.δ + T.α * T.τ) = 1 - T.δ := by
      dsimp [α]; field_simp [(sub_pos.mpr T.hτ1).ne']; ring
    have h4096 : (4096 : ℝ) ≤ T.q (j + 1) := by exact_mod_cast T.hQ₀_base.trans hQ
    have hhalf : (64 : ℝ) ≤ (T.q (j + 1) : ℝ) ^ (1 - T.δ) :=
      calc (64 : ℝ) = (4096 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (4096 : ℝ) = (64 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ (T.q (j + 1) : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) h4096 (by norm_num)
        _ ≤ (T.q (j + 1) : ℝ) ^ (1 - T.δ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [T.hδ_half])
    calc (2 : ℝ) ≤ (1 / 32 : ℝ) * (T.q (j + 1) : ℝ) ^ (1 - T.δ) := by linarith
      _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (T.q (j + 1) : ℝ) ^ T.α) *
            ((1 / 4 : ℝ) * (T.q (j + 1) : ℝ) ^ (-(1 + T.δ + T.α * T.τ))) := by
          rw [← hexp, Real.rpow_add hqpos]; ring
      _ ≤ (1 / 4 : ℝ) * (T.q (j + 2) : ℝ) * T.r (j + 1) := by gcongr

private lemma L_bounds (T : SingCantor m) (k : ℕ) :
    2 ≤ T.L (k + 1) ∧ (1 / 8 : ℝ) * (T.q (k + 1) : ℝ) * T.r k ≤ (T.L (k + 1) : ℝ) ∧
      (T.L (k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (T.q (k + 1) : ℝ) * T.r k := by
  have h2 := T.two_le_quarter_q_mul_r k
  have hgt : (1 / 4 : ℝ) * (T.q (k + 1) : ℝ) * T.r k - 1 < (T.L (k + 1) : ℝ) := by
    dsimp [L]; linarith [Nat.lt_floor_add_one ((1 / 4 : ℝ) * (T.q (k + 1) : ℝ) * T.r k)]
  exact ⟨Nat.le_floor h2, by linarith, Nat.floor_le (by linarith)⟩

private lemma step_growth (T : SingCantor m) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (T.L (k + 1) : ℝ) ^ m * (T.r (k + 1) / T.r k) ^ T.s := by
  obtain ⟨hQ, _, hlow, hhi⟩ := T.q_props k hk
  have hqpos := T.q_pos k
  let E : ℝ := 1 + T.δ + T.α * T.τ
  have hE_pos : 0 < E := by
    have := T.two_lt_α; have := T.hδ0; have := T.hτ0; dsimp [E]; positivity
  have hexp1 : T.α + -E = 1 - T.δ := by
    dsimp [E, α]; field_simp [(sub_pos.mpr T.hτ1).ne']; ring
  have hL_ge : (1 / 64 : ℝ) * (T.q k : ℝ) ^ (1 - T.δ) ≤ (T.L (k + 1) : ℝ) := by
    calc (1 / 64 : ℝ) * (T.q k : ℝ) ^ (1 - T.δ)
        = (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (T.q k : ℝ) ^ T.α) *
            ((1 / 4 : ℝ) * (T.q k : ℝ) ^ (-E)) := by rw [← hexp1, Real.rpow_add hqpos]; ring
      _ ≤ (1 / 8 : ℝ) * (T.q (k + 1) : ℝ) * T.r k := by gcongr; exact (T.r_bounds hk).1
      _ ≤ (T.L (k + 1) : ℝ) := (T.L_bounds k).2.1
  have hr_ge : (1 / 2 : ℝ) * (T.q k : ℝ) ^ (-(T.α - 1) * E) ≤ T.r (k + 1) / T.r k := by
    have hr1 : (1 / 4 : ℝ) * (T.q k : ℝ) ^ (-T.α * E) ≤ T.r (k + 1) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (T.q_pos _) hhi (neg_nonpos.mpr hE_pos.le)
      rw [← Real.rpow_mul hqpos.le, show T.α * -E = -T.α * E by ring] at h1
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (T.r_bounds (by omega)).1
    have hdiv : (T.q k : ℝ) ^ (-T.α * E) / (T.q k : ℝ) ^ (-E) =
        (T.q k : ℝ) ^ (-(T.α - 1) * E) := by rw [← Real.rpow_sub hqpos]; ring_nf
    calc (1 / 2 : ℝ) * (T.q k : ℝ) ^ (-(T.α - 1) * E)
        = ((1 / 4 : ℝ) * (T.q k : ℝ) ^ (-T.α * E)) /
            ((1 / 2 : ℝ) * (T.q k : ℝ) ^ (-E)) := by rw [← hdiv]; ring
      _ ≤ T.r (k + 1) / T.r k :=
          div_le_div₀ (T.r_pos _).le hr1 (T.r_pos k) (T.r_bounds hk).2
  have hη_ge : (64 : ℝ) ^ m * (2 : ℝ) ^ T.s ≤ (T.q k : ℝ) ^ T.η :=
    T.hQ₀_eta.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hQ) T.hη.le)
  have hpowL : (1 / 64 : ℝ) ^ m * (T.q k : ℝ) ^ ((m : ℝ) * (1 - T.δ)) ≤ (T.L (k + 1) : ℝ) ^ m := by
    calc (1 / 64 : ℝ) ^ m * (T.q k : ℝ) ^ ((m : ℝ) * (1 - T.δ))
        = ((1 / 64 : ℝ) * (T.q k : ℝ) ^ (1 - T.δ)) ^ m := by
          rw [mul_pow, ← Real.rpow_natCast ((T.q k : ℝ) ^ (1 - T.δ)) m,
            ← Real.rpow_mul hqpos.le, mul_comm (1 - T.δ) (m : ℝ)]
      _ ≤ (T.L (k + 1) : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hL_ge m
  have hpowR : (1 / 2 : ℝ) ^ T.s * (T.q k : ℝ) ^ (-(T.α - 1) * E * T.s) ≤
      (T.r (k + 1) / T.r k) ^ T.s := by
    calc (1 / 2 : ℝ) ^ T.s * (T.q k : ℝ) ^ (-(T.α - 1) * E * T.s)
        = ((1 / 2 : ℝ) * (T.q k : ℝ) ^ (-(T.α - 1) * E)) ^ T.s := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hqpos _).le,
            ← Real.rpow_mul hqpos.le]
      _ ≤ (T.r (k + 1) / T.r k) ^ T.s := Real.rpow_le_rpow (by positivity) hr_ge T.hs0.le
  have hcomb : (T.q k : ℝ) ^ ((m : ℝ) * (1 - T.δ)) * (T.q k : ℝ) ^ (-(T.α - 1) * E * T.s) =
      (T.q k : ℝ) ^ T.η := by rw [← Real.rpow_add hqpos]; congr 1; dsimp [η, E]; ring
  have hinv_c : (1 / 64 : ℝ) ^ m * (1 / 2 : ℝ) ^ T.s * ((64 : ℝ) ^ m * (2 : ℝ) ^ T.s) = 1 := by
    rw [one_div, inv_pow, one_div, Real.inv_rpow zero_le_two]
    field_simp [(by positivity : (64 : ℝ) ^ m ≠ 0), (Real.rpow_pos_of_pos zero_lt_two _).ne']
  calc (1 : ℝ)
      = (1 / 64 : ℝ) ^ m * (1 / 2 : ℝ) ^ T.s * ((64 : ℝ) ^ m * (2 : ℝ) ^ T.s) := hinv_c.symm
    _ ≤ (1 / 64 : ℝ) ^ m * (1 / 2 : ℝ) ^ T.s * (T.q k : ℝ) ^ T.η := by gcongr
    _ = ((1 / 64 : ℝ) ^ m * (T.q k : ℝ) ^ ((m : ℝ) * (1 - T.δ))) *
          ((1 / 2 : ℝ) ^ T.s * (T.q k : ℝ) ^ (-(T.α - 1) * E * T.s)) := by rw [← hcomb]; ring
    _ ≤ (T.L (k + 1) : ℝ) ^ m * (T.r (k + 1) / T.r k) ^ T.s :=
        mul_le_mul hpowL hpowR (by positivity) (by positivity)

/-! #### Cantor Tree Structure, Separation, and Singular Inclusion -/

private def Idx (T : SingCantor m) : ℕ → Type
  | 0 => Unit
  | k + 1 => T.Idx k × (Fin m → Fin (T.L (k + 1)))

private noncomputable instance instFintypeIdx (T : SingCantor m) : ∀ k, Fintype (T.Idx k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
      let _ := instFintypeIdx T k
      inferInstanceAs (Fintype (T.Idx k × (Fin m → Fin (T.L (k + 1)))))

private lemma card_idx_succ (T : SingCantor m) (k : ℕ) :
    Fintype.card (T.Idx (k + 1)) = Fintype.card (T.Idx k) * (T.L (k + 1)) ^ m := by
  change Fintype.card (T.Idx k × (Fin m → Fin (T.L (k + 1)))) = _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma card_idx_pos (T : SingCantor m) : ∀ k, 0 < Fintype.card (T.Idx k)
  | 0 => by change 0 < Fintype.card Unit; simp
  | k + 1 => by
      rw [card_idx_succ]
      exact Nat.mul_pos (T.card_idx_pos k) (Nat.pow_pos (by have := (T.L_bounds k).1; omega))

private lemma exists_inv_card_le (T : SingCantor m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, (Fintype.card (T.Idx k) : ℝ)⁻¹ ≤ C₁ * (T.r k) ^ T.s := by
  have hmono : ∀ k : ℕ, 1 ≤ k →
      (Fintype.card (T.Idx 1) : ℝ) * (T.r 1) ^ T.s ≤
        (Fintype.card (T.Idx k) : ℝ) * (T.r k) ^ T.s := by
    intro k hk; induction k with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => exact le_rfl
      | succ i =>
        have hr_eq : (T.r (i + 2)) ^ T.s =
            (T.r (i + 1)) ^ T.s * (T.r (i + 2) / T.r (i + 1)) ^ T.s := by
          rw [Real.div_rpow (T.r_pos _).le (T.r_pos _).le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos (T.r_pos _) _).ne']
        have hnn : 0 ≤ (Fintype.card (T.Idx (i + 1)) : ℝ) * (T.r (i + 1)) ^ T.s :=
          mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (T.r_pos _) _).le
        refine (ih (by omega)).trans ?_
        calc (Fintype.card (T.Idx (i + 1)) : ℝ) * (T.r (i + 1)) ^ T.s
            = ((Fintype.card (T.Idx (i + 1)) : ℝ) * (T.r (i + 1)) ^ T.s) * 1 := (mul_one _).symm
          _ ≤ ((Fintype.card (T.Idx (i + 1)) : ℝ) * (T.r (i + 1)) ^ T.s) *
                ((T.L (i + 2) : ℝ) ^ m * (T.r (i + 2) / T.r (i + 1)) ^ T.s) :=
              mul_le_mul_of_nonneg_left (T.step_growth (k := i + 1) (by omega)) hnn
          _ = (Fintype.card (T.Idx (i + 2)) : ℝ) * (T.r (i + 2)) ^ T.s := by
              rw [T.card_idx_succ (i + 1), Nat.cast_mul, Nat.cast_pow, hr_eq]; ring
  let C₁ : ℝ := max ((T.r 0) ^ T.s)⁻¹ (((Fintype.card (T.Idx 1) : ℝ) * (T.r 1) ^ T.s)⁻¹)
  refine ⟨C₁, lt_max_of_lt_left (inv_pos.mpr (Real.rpow_pos_of_pos (T.r_pos 0) _)), fun k ↦ ?_⟩
  cases k with
  | zero =>
    have hc : Fintype.card (T.Idx 0) = 1 := rfl
    rw [hc, Nat.cast_one, inv_one]
    have hrp := Real.rpow_pos_of_pos (T.r_pos 0) T.s
    calc (1 : ℝ) = ((T.r 0) ^ T.s)⁻¹ * (T.r 0) ^ T.s := (inv_mul_cancel₀ hrp.ne').symm
      _ ≤ C₁ * (T.r 0) ^ T.s := mul_le_mul_of_nonneg_right (le_max_left _ _) hrp.le
  | succ j =>
    have hcard_pos : (0 : ℝ) < Fintype.card (T.Idx (j + 1)) := by exact_mod_cast T.card_idx_pos _
    have hb_pos : 0 < (Fintype.card (T.Idx 1) : ℝ) * (T.r 1) ^ T.s :=
      mul_pos (by exact_mod_cast T.card_idx_pos 1) (Real.rpow_pos_of_pos (T.r_pos 1) T.s)
    rw [inv_le_iff_one_le_mul₀ hcard_pos]
    calc (1 : ℝ) = ((Fintype.card (T.Idx 1) : ℝ) * (T.r 1) ^ T.s)⁻¹ *
            ((Fintype.card (T.Idx 1) : ℝ) * (T.r 1) ^ T.s) := (inv_mul_cancel₀ hb_pos.ne').symm
      _ ≤ C₁ * ((Fintype.card (T.Idx (j + 1)) : ℝ) * (T.r (j + 1)) ^ T.s) :=
          mul_le_mul (le_max_right _ _) (hmono (j + 1) (by omega)) hb_pos.le
            (le_trans (inv_nonneg.mpr hb_pos.le) (le_max_right _ _))
      _ = C₁ * (T.r (j + 1)) ^ T.s * (Fintype.card (T.Idx (j + 1)) : ℝ) := by ring

private noncomputable def pStart (T : SingCantor m) (k : ℕ) (c : Fin m → ℝ) (i : Fin m) : ℤ :=
  ⌈(T.q (k + 1) : ℝ) * (c i - T.r k + T.r (k + 1)) - T.γ i⌉

private noncomputable def center (T : SingCantor m) : (k : ℕ) → T.Idx k → (Fin m → ℝ)
  | 0, _ => fun _ ↦ (1 / 2 : ℝ)
  | k + 1, (parent, a) => fun i ↦
      (((T.pStart k (T.center k parent) i + 2 * ((a i : ℕ) : ℤ) : ℤ) : ℝ) + T.γ i) /
        (T.q (k + 1) : ℝ)

private lemma center_sub_same_parent (T : SingCantor m) (k : ℕ) (p : T.Idx k)
    (a b : Fin m → Fin (T.L (k + 1))) (i : Fin m) :
    T.center (k + 1) (p, a) i - T.center (k + 1) (p, b) i =
      2 * ((a i : ℝ) - (b i : ℝ)) / (T.q (k + 1) : ℝ) := by dsimp [center]; push_cast; ring

private lemma ball_subset_parent (T : SingCantor m) (k : ℕ) (p : T.Idx k)
    (a : Fin m → Fin (T.L (k + 1))) :
    closedBall (T.center (k + 1) (p, a)) (T.r (k + 1)) ⊆ closedBall (T.center k p) (T.r k) := by
  intro x hx
  rw [mem_closedBall, dist_pi_le_iff (T.r_pos k).le]; intro i
  rw [mem_closedBall, dist_pi_le_iff (T.r_pos (k + 1)).le] at hx
  have hxi : |x i - T.center (k + 1) (p, a) i| ≤ T.r (k + 1) := by simpa [Real.dist_eq] using hx i
  have hqpos := T.q_pos (k + 1)
  have hceil_le := Int.le_ceil ((T.q (k + 1) : ℝ) * (T.center k p i - T.r k + T.r (k + 1)) - T.γ i)
  have hceil_lt :=
    Int.ceil_lt_add_one ((T.q (k + 1) : ℝ) * (T.center k p i - T.r k + T.r (k + 1)) - T.γ i)
  have ha_le : ((a i : ℕ) : ℝ) ≤ (T.L (k + 1) : ℝ) - 1 := by
    have : ((a i : ℕ) : ℝ) + 1 ≤ (T.L (k + 1) : ℝ) := by exact_mod_cast (a i).isLt
    linarith
  have hc_low : T.center k p i - T.r k + T.r (k + 1) ≤ T.center (k + 1) (p, a) i := by
    dsimp only [center, pStart]; rw [le_div_iff₀ hqpos]; push_cast
    linarith [hceil_le, Nat.cast_nonneg (α := ℝ) (a i : ℕ)]
  have hc_hi : T.center (k + 1) (p, a) i ≤ T.center k p i + T.r k - T.r (k + 1) := by
    dsimp only [center, pStart]; rw [div_le_iff₀ hqpos]; push_cast
    linarith [hceil_lt, (T.L_bounds k).2.2, T.q_mul_r_le (k + 1),
      mul_nonneg hqpos.le (T.r_pos k).le]
  rw [Real.dist_eq, abs_le]; rw [abs_le] at hxi; constructor <;> linarith

private lemma ball_sep (T : SingCantor m) : ∀ (k : ℕ) (idx₁ idx₂ : T.Idx k), idx₁ ≠ idx₂ →
    ∀ x ∈ closedBall (T.center k idx₁) (T.r k), ∀ y ∈ closedBall (T.center k idx₂) (T.r k),
      1 / (T.q k : ℝ) ≤ dist x y
  | 0, (), (), hne, _, _, _, _ => False.elim (hne rfl)
  | k + 1, (p₁, a₁), (p₂, a₂), hne, x, hx, y, hy => by
      by_cases hp : p₁ = p₂
      · subst hp
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun (h : a₁ = a₂) ↦ hne (by subst h; rfl))
        have hdiff_nat : (1 : ℝ) ≤ |(a₁ i : ℝ) - (a₂ i : ℝ)| := by
          rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h)) with hlt | hgt
          · have hR : ((a₁ i).val : ℝ) + 1 ≤ ((a₂ i).val : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have hR : ((a₂ i).val : ℝ) + 1 ≤ ((a₁ i).val : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hqpos := T.q_pos (k + 1)
        have hcdist : 2 * (1 / (T.q (k + 1) : ℝ)) ≤
            dist (T.center (k + 1) (p₁, a₁)) (T.center (k + 1) (p₁, a₂)) := by
          calc 2 * (1 / (T.q (k + 1) : ℝ))
              ≤ 2 * |(a₁ i : ℝ) - (a₂ i : ℝ)| / (T.q (k + 1) : ℝ) := by
                rw [show 2 * (1 / (T.q (k + 1) : ℝ)) = 2 * 1 / (T.q (k + 1) : ℝ) by ring]; gcongr
            _ = dist (T.center (k + 1) (p₁, a₁) i) (T.center (k + 1) (p₁, a₂) i) := by
                rw [Real.dist_eq, T.center_sub_same_parent, abs_div, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hqpos]
            _ ≤ dist (T.center (k + 1) (p₁, a₁)) (T.center (k + 1) (p₁, a₂)) :=
                dist_le_pi_dist _ _ i
        have hr_le : T.r (k + 1) ≤ (1 / 4) * (1 / (T.q (k + 1) : ℝ)) := by
          rw [show (1 / 4 : ℝ) * (1 / (T.q (k + 1) : ℝ)) = (1 / 4) / (T.q (k + 1) : ℝ) by ring,
            le_div_iff₀ hqpos, mul_comm]
          exact T.q_mul_r_le (k + 1)
        have htri := dist_triangle4 (T.center (k + 1) (p₁, a₁)) x y (T.center (k + 1) (p₁, a₂))
        rw [mem_closedBall] at hx hy; rw [dist_comm (T.center (k + 1) (p₁, a₁)) x] at htri
        linarith [one_div_pos.mpr hqpos]
      · have hqle : 1 / (T.q (k + 1) : ℝ) ≤ 1 / (T.q k : ℝ) :=
          one_div_le_one_div_of_le (T.q_pos k) (by exact_mod_cast T.q_mono (Nat.le_succ k))
        exact hqle.trans (T.ball_sep k p₁ p₂ hp x (T.ball_subset_parent k p₁ a₁ hx) y
          (T.ball_subset_parent k p₂ a₂ hy))

private noncomputable def level (T : SingCantor m) (k : ℕ) : Set (Fin m → ℝ) :=
  ⋃ idx : T.Idx k, closedBall (T.center k idx) (T.r k)

private noncomputable def set (T : SingCantor m) : Set (Fin m → ℝ) := ⋂ k : ℕ, T.level k

private lemma level_succ_subset (T : SingCantor m) (k : ℕ) : T.level (k + 1) ⊆ T.level k := by
  rintro x hx; obtain ⟨⟨p, a⟩, hx⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨p, T.ball_subset_parent k p a hx⟩

private lemma isCompact_level (T : SingCantor m) (k : ℕ) : IsCompact (T.level k) :=
  isCompact_iUnion fun _ ↦ isCompact_closedBall _ _

private lemma isCompact_set (T : SingCantor m) : IsCompact T.set :=
  (T.isCompact_level 0).of_isClosed_subset
    (isClosed_iInter fun k ↦ (T.isCompact_level k).isClosed) (iInter_subset _ 0)

private lemma set_subset_singular (T : SingCantor m) :
    (colVecEquiv m).symm '' T.set ⊆ inhomSingularMat m 1 T.γ (m * T.τ) := by
  rintro _ ⟨x, hx, rfl⟩
  have hcube : (colVecEquiv m).symm x ∈ unitCubeMat m 1 := by
    obtain ⟨⟨⟩, hx0⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
    rw [mem_unitCubeMat]; intro i j
    rw [mem_closedBall, dist_pi_le_iff (T.r_pos 0).le] at hx0
    have hxi : |x i - 1 / 2| ≤ 1 / 4 := by simpa [center, r, Real.dist_eq] using hx0 i
    rw [abs_le] at hxi; change x i ∈ Set.Ico (0 : ℝ) 1; constructor <;> linarith
  rw [mem_inhomSingularMat]; intro ε hε
  refine ⟨hcube, T.hγ, ?_⟩
  have h_tend : Tendsto (fun k : ℕ ↦ (T.q k : ℝ) ^ (-T.δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop T.hδ0).comp <|
      tendsto_atTop_mono (fun k ↦ by simpa using (Nat.cast_le (α := ℝ).mpr (T.two_pow_le_q k)))
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (h_tend.eventually (Iio_mem_nhds (Real.rpow_pos_of_pos hε (1 / (m : ℝ)))))
  let K : ℕ := max K₀ 1
  have hK_bd : (T.q K : ℝ) ^ (-T.δ) < ε ^ (1 / (m : ℝ)) := hK₀ K (le_max_left _ _)
  filter_upwards [Filter.eventually_ge_atTop (T.q K)] with T_nat hT_ge
  have hex : ∃ j : ℕ, T_nat < T.q j :=
    ⟨T_nat + 1, ((Nat.lt_two_pow_self (n := T_nat + 1)).trans_le' (by omega)).trans_le
      (T.two_pow_le_q (T_nat + 1))⟩
  classical
  let j : ℕ := Nat.find hex
  have hj_gt : K < j := by
    by_contra hle; exact (Nat.find_spec hex).not_ge ((T.q_mono (not_lt.mp hle)).trans hT_ge)
  let k' : ℕ := j - 2
  have hk_ge_K : K ≤ k' + 1 := by omega
  have hqk_le : T.q (k' + 1) ≤ T_nat := not_lt.mp (Nat.find_min hex (by omega : k' + 1 < j))
  have hT_lt : T_nat < T.q (k' + 2) := (show k' + 2 = j by omega) ▸ Nat.find_spec hex
  let qVec : Fin 1 → ℤ := fun _ ↦ (T.q (k' + 1) : ℤ)
  have hnorm : intVecSupNorm qVec = T.q (k' + 1) := by simp [intVecSupNorm_def, qVec]
  have hqk_ge1 : 1 ≤ T.q (k' + 1) := Nat.one_le_two_pow.trans (T.two_pow_le_q (k' + 1))
  have hTpos : (0 : ℝ) < T_nat := by exact_mod_cast hqk_ge1.trans hqk_le
  refine ⟨qVec, by rw [hnorm, pow_one]; exact hqk_ge1, by rw [hnorm, pow_one]; exact hqk_le, ?_⟩
  obtain ⟨⟨p, a⟩, hx_ball⟩ := mem_iUnion.mp (mem_iInter.mp hx (k' + 1))
  have hd_lt : distIntVec (affineResidual ((colVecEquiv m).symm x) T.γ qVec) <
      ε ^ (1 / (m : ℝ)) * (T_nat : ℝ) ^ (-T.τ) := by
    rw [distIntVec_lt_iff T.hm]; intro i
    let p_int : ℤ := T.pStart k' (T.center k' p) i + 2 * ((a i : ℕ) : ℤ)
    have hqpos := T.q_pos (k' + 1)
    have hxi : |x i - T.center (k' + 1) (p, a) i| ≤ T.r (k' + 1) := by
      rw [mem_closedBall, dist_pi_le_iff (T.r_pos _).le] at hx_ball
      simpa [Real.dist_eq] using hx_ball i
    have hcol_i : (colVecEquiv m).symm x i 0 = x i := rfl
    have hres_eq : affineResidual ((colVecEquiv m).symm x) T.γ qVec i - (p_int : ℝ) =
        (T.q (k' + 1) : ℝ) * (x i - T.center (k' + 1) (p, a) i) := by
      simp only [affineResidual_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hcol_i, qVec, Int.cast_natCast]
      change x i * (T.q (k' + 1) : ℝ) - T.γ i - (p_int : ℝ) =
        (T.q (k' + 1) : ℝ) * (x i - ((p_int : ℝ) + T.γ i) / (T.q (k' + 1) : ℝ))
      field_simp [hqpos.ne']; ring
    have h1 : (T.q (k' + 1) : ℝ) ^ (-T.δ) ≤ (T.q K : ℝ) ^ (-T.δ) :=
      Real.rpow_le_rpow_of_nonpos (T.q_pos K) (by exact_mod_cast T.q_mono hk_ge_K)
        (neg_nonpos.mpr T.hδ0.le)
    have h2 : (T.q (k' + 2) : ℝ) ^ (-T.τ) ≤ (T_nat : ℝ) ^ (-T.τ) :=
      Real.rpow_le_rpow_of_nonpos hTpos (by exact_mod_cast hT_lt.le) (neg_nonpos.mpr T.hτ0.le)
    have hεp := Real.rpow_pos_of_pos hε (1 / (m : ℝ))
    have hTp := Real.rpow_pos_of_pos hTpos (-T.τ)
    calc Real.distInt (affineResidual ((colVecEquiv m).symm x) T.γ qVec i)
        ≤ |affineResidual ((colVecEquiv m).symm x) T.γ qVec i - (p_int : ℝ)| :=
          Real.distInt_le_abs_sub_int _ p_int
      _ = (T.q (k' + 1) : ℝ) * |x i - T.center (k' + 1) (p, a) i| := by
          rw [hres_eq, abs_mul, abs_of_pos hqpos]
      _ ≤ (1 / 4 : ℝ) * (T.q (k' + 1) : ℝ) ^ (-T.δ) * (T.q (k' + 2) : ℝ) ^ (-T.τ) :=
          (mul_le_mul_of_nonneg_left hxi hqpos.le).trans_eq (T.q_mul_r_succ k')
      _ ≤ (1 / 4 : ℝ) * (T.q K : ℝ) ^ (-T.δ) * (T_nat : ℝ) ^ (-T.τ) := by gcongr
      _ < (1 / 4 : ℝ) * ε ^ (1 / (m : ℝ)) * (T_nat : ℝ) ^ (-T.τ) := by gcongr
      _ < ε ^ (1 / (m : ℝ)) * (T_nat : ℝ) ^ (-T.τ) := by nlinarith
  calc distIntVec (affineResidual ((colVecEquiv m).symm x) T.γ qVec) ^ m
      < (ε ^ (1 / (m : ℝ)) * (T_nat : ℝ) ^ (-T.τ)) ^ m :=
        pow_lt_pow_left₀ hd_lt (distIntVec_nonneg _) (by have := T.hm; omega)
    _ = ε * dirichletPowerRate (m * T.τ) T_nat := by
        rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hε.le (by have := T.hm; omega),
          ← Real.rpow_natCast ((T_nat : ℝ) ^ (-T.τ)) m, ← Real.rpow_mul hTpos.le,
          dirichletPowerRate_apply]; congr 2; ring

/-! #### Finite-Covering Mass Distribution Principle -/

private noncomputable def hit (T : SingCantor m) (k : ℕ) (U : Set (Fin m → ℝ)) :
    Finset (T.Idx k) := by
  classical
  exact Finset.univ.filter fun idx ↦ (closedBall (T.center k idx) (T.r k) ∩ U).Nonempty

private lemma mem_hit (T : SingCantor m) (k : ℕ) (U : Set (Fin m → ℝ)) (idx : T.Idx k) :
    idx ∈ T.hit k U ↔ (closedBall (T.center k idx) (T.r k) ∩ U).Nonempty := by
  classical simp [hit]

private noncomputable def weight (T : SingCantor m) (k : ℕ) (U : Set (Fin m → ℝ)) : ℝ :=
  ((T.hit k U).card : ℝ) / (Fintype.card (T.Idx k) : ℝ)

private lemma weight_empty (T : SingCantor m) (k : ℕ) : T.weight k ∅ = 0 := by
  have hemp : T.hit k ∅ = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun idx h ↦ by simp [mem_hit] at h
  simp [weight, hemp]

private lemma weight_anti (T : SingCantor m) (U : Set (Fin m → ℝ)) :
    Antitone (fun k ↦ T.weight k U) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hsub : T.hit (k + 1) U ⊆
      T.hit k U ×ˢ (Finset.univ : Finset (Fin m → Fin (T.L (k + 1)))) := by
    intro idx hmem; rw [mem_hit] at hmem; rcases idx with ⟨p, a⟩
    change (p, a) ∈ T.hit k U ×ˢ (Finset.univ : Finset (Fin m → Fin (T.L (k + 1))))
    rw [Finset.mem_product, mem_hit]
    exact ⟨hmem.mono (inter_subset_inter_left U (T.ball_subset_parent k p a)), Finset.mem_univ a⟩
  have hcard : ((T.hit (k + 1) U).card : ℝ) ≤ ((T.hit k U).card : ℝ) * (T.L (k + 1) : ℝ) ^ m := by
    have hprod_card :
        (T.hit k U ×ˢ (Finset.univ : Finset (Fin m → Fin (T.L (k + 1))))).card =
          (T.hit k U).card * (T.L (k + 1)) ^ m := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    have hnat : (T.hit (k + 1) U).card ≤ (T.hit k U).card * (T.L (k + 1)) ^ m :=
      (Finset.card_le_card hsub).trans_eq hprod_card
    exact_mod_cast hnat
  have hLpos : (0 : ℝ) < (T.L (k + 1) : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (by have := (T.L_bounds k).1; omega : 0 < T.L (k + 1))) m
  have hNpos : (0 : ℝ) < Fintype.card (T.Idx k) := by exact_mod_cast T.card_idx_pos k
  dsimp [weight]
  rw [card_idx_succ, Nat.cast_mul, Nat.cast_pow, div_le_div_iff₀ (mul_pos hNpos hLpos) hNpos]
  nlinarith

private lemma one_le_sum_weight_of_cover (T : SingCantor m) {K : ℕ} {F : Finset ℕ}
    {V : ℕ → Set (Fin m → ℝ)} (hcov : T.level K ⊆ ⋃ n ∈ F, V n) :
    1 ≤ ∑ n ∈ F, T.weight K (V n) := by
  classical
  have huniv : (Finset.univ : Finset (T.Idx K)) ⊆ F.biUnion fun n ↦ T.hit K (V n) := fun idx _ ↦ by
    obtain ⟨n, hnF, hnV⟩ := mem_iUnion₂.mp
      (hcov (mem_iUnion.mpr ⟨idx, mem_closedBall_self (T.r_pos K).le⟩))
    exact Finset.mem_biUnion.mpr ⟨n, hnF,
      (T.mem_hit K (V n) idx).mpr ⟨T.center K idx, mem_closedBall_self (T.r_pos K).le, hnV⟩⟩
  have hcardR : (Fintype.card (T.Idx K) : ℝ) ≤ ∑ n ∈ F, ((T.hit K (V n)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card huniv).trans Finset.card_biUnion_le
  simp only [weight, ← Finset.sum_div]
  rwa [one_le_div (by exact_mod_cast T.card_idx_pos K)]

private lemma card_hit_le_one_of_diam_lt (T : SingCantor m) {k : ℕ} {U : Set (Fin m → ℝ)} {d : ℝ}
    (hdist : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ d) (hd : d < 1 / (T.q k : ℝ)) :
    (T.hit k U).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun idx₁ h₁ idx₂ h₂ ↦ ?_
  by_contra hne
  obtain ⟨x, hx₁, hxU⟩ := (T.mem_hit k U idx₁).mp h₁
  obtain ⟨y, hy₂, hyU⟩ := (T.mem_hit k U idx₂).mp h₂
  linarith [T.ball_sep k idx₁ idx₂ hne x hx₁ y hy₂, hdist x hxU y hyU]

private lemma card_hit_succ_le_of_parent_le_one (T : SingCantor m) {k : ℕ} {U : Set (Fin m → ℝ)}
    {d : ℝ} (hdist : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ d) (hge : 1 / (T.q (k + 1) : ℝ) ≤ d)
    (hk1 : (T.hit k U).card ≤ 1) :
    ((T.hit (k + 1) U).card : ℝ) ≤ (2 * d * (T.q (k + 1) : ℝ)) ^ m := by
  classical
  have hqpos := T.q_pos (k + 1)
  have h1_le : 1 ≤ d * (T.q (k + 1) : ℝ) := (div_le_iff₀ hqpos).mp hge
  rcases (T.hit (k + 1) U).eq_empty_or_nonempty with hemp | ⟨⟨p₀, a₀⟩, hmem₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; exact pow_nonneg (by linarith) m
  have hp_hit : ∀ {p : T.Idx k} {a : Fin m → Fin (T.L (k + 1))},
      (p, a) ∈ T.hit (k + 1) U → p ∈ T.hit k U := fun hmem ↦
    (T.mem_hit k U _).mpr (((T.mem_hit (k + 1) U _).mp hmem).mono
      (inter_subset_inter_left U (T.ball_subset_parent k _ _)))
  have hp_eq : ∀ idx ∈ T.hit (k + 1) U, idx.1 = p₀ := fun ⟨p, a⟩ hmem ↦
    Finset.card_le_one.mp hk1 p (hp_hit hmem) p₀ (hp_hit hmem₀)
  let S : Fin m → Finset (Fin (T.L (k + 1))) := fun i ↦ (T.hit (k + 1) U).image fun idx ↦ idx.2 i
  have hsub : T.hit (k + 1) U ⊆ ({p₀} : Finset (T.Idx k)) ×ˢ Fintype.piFinset S := by
    intro ⟨p, a⟩ hmem
    change (p, a) ∈ ({p₀} : Finset (T.Idx k)) ×ˢ Fintype.piFinset S
    rw [Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset]
    exact ⟨hp_eq (p, a) hmem, fun i ↦ Finset.mem_image.mpr ⟨(p, a), hmem, rfl⟩⟩
  have hS_card : ∀ i : Fin m, ((S i).card : ℝ) ≤ 2 * d * (T.q (k + 1) : ℝ) := fun i ↦ by
    have hSne : (S i).Nonempty := ⟨a₀ i, Finset.mem_image.mpr ⟨(p₀, a₀), hmem₀, rfl⟩⟩
    let lo := (S i).min' hSne; let hi := (S i).max' hSne
    have hle_lh : lo.val ≤ hi.val := Finset.min'_le (S i) hi (Finset.max'_mem (S i) hSne)
    have hcard_le : (S i).card ≤ hi.val - lo.val + 1 := by
      have hsv : (S i).image Fin.val ⊆ Finset.Icc lo.val hi.val := fun v hv ↦ by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le (S i) b hb, Finset.le_max' (S i) b hb⟩
      calc (S i).card = ((S i).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc lo.val hi.val).card := Finset.card_le_card hsv
        _ = hi.val - lo.val + 1 := by rw [Nat.card_Icc]; omega
    obtain ⟨⟨p₁, a₁⟩, h1, ha₁⟩ := Finset.mem_image.mp (Finset.min'_mem (S i) hSne)
    obtain ⟨⟨p₂, a₂⟩, h2, ha₂⟩ := Finset.mem_image.mp (Finset.max'_mem (S i) hSne)
    have hp1 : p₁ = p₀ := hp_eq (p₁, a₁) h1
    have hp2 : p₂ = p₀ := hp_eq (p₂, a₂) h2
    subst p₁; subst p₂
    have ha₁' : a₁ i = lo := ha₁; have ha₂' : a₂ i = hi := ha₂
    obtain ⟨x, hx₁, hxU⟩ := (T.mem_hit (k + 1) U (p₀, a₁)).mp h1
    obtain ⟨y, hy₂, hyU⟩ := (T.mem_hit (k + 1) U (p₀, a₂)).mp h2
    have hx_c : |x i - T.center (k + 1) (p₀, a₁) i| ≤ T.r (k + 1) := by
      rw [mem_closedBall, dist_pi_le_iff (T.r_pos _).le] at hx₁; simpa [Real.dist_eq] using hx₁ i
    have hy_c : |y i - T.center (k + 1) (p₀, a₂) i| ≤ T.r (k + 1) := by
      rw [mem_closedBall, dist_pi_le_iff (T.r_pos _).le] at hy₂; simpa [Real.dist_eq] using hy₂ i
    have hxy : |y i - x i| ≤ d := by
      simpa [Real.dist_eq] using (dist_le_pi_dist y x i).trans (hdist y hyU x hxU)
    have hdiff : 2 * ((hi.val : ℝ) - (lo.val : ℝ)) / (T.q (k + 1) : ℝ) ≤ d + 2 * T.r (k + 1) := by
      rw [← ha₁', ← ha₂', ← T.center_sub_same_parent]
      linarith [neg_le_abs (y i - T.center (k + 1) (p₀, a₂) i),
        le_abs_self (y i - x i), le_abs_self (x i - T.center (k + 1) (p₀, a₁) i)]
    have hcardR : ((S i).card : ℝ) ≤ (hi.val : ℝ) - (lo.val : ℝ) + 1 := by
      have hnat : ((S i).card : ℝ) ≤ ((hi.val - lo.val + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      rwa [Nat.cast_add, Nat.cast_sub hle_lh, Nat.cast_one] at hnat
    linarith [(div_le_iff₀ hqpos).mp hdiff, T.q_mul_r_le (k + 1)]
  have hprod_card : (({p₀} : Finset (T.Idx k)) ×ˢ Fintype.piFinset S).card =
      ∏ i : Fin m, (S i).card := by
    rw [Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset]
  have hcR : ((T.hit (k + 1) U).card : ℝ) ≤ ∏ i : Fin m, ((S i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq hprod_card
  have hprod : ∏ i : Fin m, ((S i).card : ℝ) ≤ ∏ _i : Fin m, (2 * d * (T.q (k + 1) : ℝ)) := by
    gcongr with i; exact hS_card i
  exact hcR.trans (hprod.trans (by simp))

private lemma weight_le_const_mul_rpow (T : SingCantor m) {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ k : ℕ, (Fintype.card (T.Idx k) : ℝ)⁻¹ ≤ C₁ * (T.r k) ^ T.s)
    {U : Set (Fin m → ℝ)} (hd_pos : 0 < (ediam U).toReal)
    (hd_lt : ediam U < ENNReal.ofReal (T.r 0)) {K : ℕ} (hK : T.r K ≤ (ediam U).toReal) :
    T.weight K U ≤ (16 : ℝ) ^ m * C₁ * (ediam U).toReal ^ T.s := by
  classical
  set d : ℝ := (ediam U).toReal
  have hd_lt0 : d < T.r 0 := by
    rw [← ENNReal.toReal_ofReal (T.r_pos 0).le]
    exact (ENNReal.toReal_lt_toReal hd_lt.ne_top ENNReal.ofReal_ne_top).mpr hd_lt
  have hdist : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ d := fun x hx y hy ↦ by
    have h1 : edist x y ≤ ediam U := edist_le_ediam_of_mem hx hy
    rw [edist_dist, ← ENNReal.ofReal_toReal hd_lt.ne_top] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hd_pos.le).mp h1
  have hex : ∃ j : ℕ, T.r j ≤ d := ⟨K, hK⟩
  let j : ℕ := Nat.find hex
  have hj_le : T.r j ≤ d := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra h0; have hj0 : j = 0 := by omega
    rw [hj0] at hj_le; exact hd_lt0.not_ge hj_le
  let k : ℕ := j - 1
  have hk_succ : k + 1 = j := by omega
  have hrk1_le : T.r (k + 1) ≤ d := hk_succ ▸ hj_le
  have hd_lt_rk : d < T.r k := not_le.mp (Nat.find_min hex (by omega : k < j))
  have hwm : T.weight K U ≤ T.weight (k + 1) U := T.weight_anti U (hk_succ ▸ Nat.find_min' hex hK)
  by_cases hsmall : d < 1 / (T.q (k + 1) : ℝ)
  · have hc1R : ((T.hit (k + 1) U).card : ℝ) ≤ 1 := by
      exact_mod_cast T.card_hit_le_one_of_diam_lt hdist hsmall
    calc T.weight K U ≤ T.weight (k + 1) U := hwm
      _ ≤ 1 / (Fintype.card (T.Idx (k + 1)) : ℝ) := by dsimp [weight]; gcongr
      _ = (Fintype.card (T.Idx (k + 1)) : ℝ)⁻¹ := one_div _
      _ ≤ C₁ * (T.r (k + 1)) ^ T.s := hC₁ (k + 1)
      _ ≤ C₁ * d ^ T.s := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (T.r_pos _).le hrk1_le T.hs0.le) hC₁_pos.le
      _ ≤ (16 : ℝ) ^ m * C₁ * d ^ T.s := by
          have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hpos : 0 ≤ C₁ * d ^ T.s := mul_nonneg hC₁_pos.le (Real.rpow_pos_of_pos hd_pos _).le
          calc C₁ * d ^ T.s = 1 * (C₁ * d ^ T.s) := (one_mul _).symm
            _ ≤ (16 : ℝ) ^ m * (C₁ * d ^ T.s) := mul_le_mul_of_nonneg_right h16 hpos
            _ = (16 : ℝ) ^ m * C₁ * d ^ T.s := by ring
  · have hrk_lt : T.r k < 1 / (T.q k : ℝ) := by
      rw [lt_div_iff₀ (T.q_pos k), mul_comm]; linarith [T.q_mul_r_le k]
    have hhit_card := T.card_hit_succ_le_of_parent_le_one hdist (not_lt.mp hsmall)
      (T.card_hit_le_one_of_diam_lt hdist (hd_lt_rk.trans hrk_lt))
    have hLpos : (0 : ℝ) < T.L (k + 1) := by
      exact_mod_cast (by have := (T.L_bounds k).1; omega : 0 < T.L (k + 1))
    have hratio : 2 * d * (T.q (k + 1) : ℝ) / (T.L (k + 1) : ℝ) ≤ 16 * (d / T.r k) := by
      rw [div_le_iff₀ hLpos]
      calc 2 * d * (T.q (k + 1) : ℝ)
          = 16 * (d / T.r k) * ((1 / 8 : ℝ) * (T.q (k + 1) : ℝ) * T.r k) := by
            field_simp [(T.r_pos k).ne']; ring
        _ ≤ 16 * (d / T.r k) * (T.L (k + 1) : ℝ) :=
            mul_le_mul_of_nonneg_left (T.L_bounds k).2.1 (by positivity [T.r_pos k])
    have hpow_le : (d / T.r k) ^ m ≤ (d / T.r k) ^ T.s := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos hd_pos (T.r_pos k))
        ((div_le_one (T.r_pos k)).mpr hd_lt_rk.le) T.s_lt_m.le
    have hNpos : (0 : ℝ) < Fintype.card (T.Idx k) := by exact_mod_cast T.card_idx_pos k
    calc T.weight K U ≤ T.weight (k + 1) U := hwm
      _ ≤ (2 * d * (T.q (k + 1) : ℝ)) ^ m /
            ((Fintype.card (T.Idx k) : ℝ) * (T.L (k + 1) : ℝ) ^ m) := by
          dsimp [weight]; rw [card_idx_succ, Nat.cast_mul, Nat.cast_pow]; gcongr
      _ = (2 * d * (T.q (k + 1) : ℝ) / (T.L (k + 1) : ℝ)) ^ m *
            (Fintype.card (T.Idx k) : ℝ)⁻¹ := by rw [div_pow]; field_simp [hNpos.ne', hLpos.ne']
      _ ≤ (16 * (d / T.r k)) ^ m * (Fintype.card (T.Idx k) : ℝ)⁻¹ := by gcongr
      _ = (16 : ℝ) ^ m * (d / T.r k) ^ m * (Fintype.card (T.Idx k) : ℝ)⁻¹ := by rw [mul_pow]
      _ ≤ (16 : ℝ) ^ m * (d / T.r k) ^ T.s * (C₁ * (T.r k) ^ T.s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            (hC₁ k) (by positivity) (by positivity [T.r_pos k])
      _ = (16 : ℝ) ^ m * C₁ * d ^ T.s := by
          rw [Real.div_rpow hd_pos.le (T.r_pos k).le]
          field_simp [(Real.rpow_pos_of_pos (T.r_pos k) T.s).ne']

private lemma exists_level_subset_open (T : SingCantor m) {Uopen : Set (Fin m → ℝ)}
    (hU : IsOpen Uopen) (hcov : T.set ⊆ Uopen) : ∃ K₀ : ℕ, T.level K₀ ⊆ Uopen := by
  by_contra hno; push Not at hno
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ T.level k \ Uopen) (fun k ↦ sdiff_subset_sdiff_left (T.level_succ_subset k))
    (fun k ↦ Set.sdiff_nonempty.mpr (hno k)) ((T.isCompact_level 0).diff hU)
    (fun k ↦ (T.isCompact_level k).isClosed.sdiff hU)
  exact (mem_iInter.mp hx 0).2 (hcov (mem_iInter.mpr fun k ↦ (mem_iInter.mp hx k).1))

private lemma toReal_ediam_thickening_pos {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    {A : Set (Fin m → ℝ)} (hne : (Metric.thickening r A).Nonempty)
    (hlt : ediam (Metric.thickening r A) ≠ ⊤) : 0 < (ediam (Metric.thickening r A)).toReal := by
  obtain ⟨x₀, hx₀⟩ := (thickening_nonempty_iff_of_pos hr).mp hne
  let i₀ : Fin m := ⟨0, hm⟩
  let x₁ : Fin m → ℝ := Function.update x₀ i₀ (x₀ i₀ + r / 2)
  have hdist_eq : dist x₁ x₀ = r / 2 := by
    refine le_antisymm ?_ ?_
    · rw [dist_pi_le_iff (half_pos hr).le]; intro i
      by_cases hi : i = i₀
      · subst hi; simp [x₁, abs_of_pos hr]
      · simp [x₁, hi, (half_pos hr).le]
    · calc r / 2 = dist (x₁ i₀) (x₀ i₀) := by simp [x₁, abs_of_pos hr]
        _ ≤ dist x₁ x₀ := dist_le_pi_dist x₁ x₀ i₀
  have hed_pos : 0 < ediam (Metric.thickening r A) :=
    (ENNReal.ofReal_pos.mpr (half_pos hr)).trans_le <| by
      rw [← hdist_eq, ← edist_dist]
      exact edist_le_ediam_of_mem (mem_thickening_iff.mpr ⟨x₀, hx₀, by linarith⟩)
        (self_subset_thickening hr A hx₀)
  exact ENNReal.toReal_pos hed_pos.ne' hlt

private lemma hausdorffMeasure_ne_zero (T : SingCantor m) : μH[T.s] T.set ≠ 0 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := T.exists_inv_card_le
  let C : ℝ := (16 : ℝ) ^ m * C₁
  have hC_pos : 0 < C := by dsimp [C]; positivity
  suffices hlow : ENNReal.ofReal C⁻¹ ≤ μH[T.s] T.set by
    exact ((ENNReal.ofReal_pos.mpr (inv_pos.mpr hC_pos)).trans_le hlow).ne'
  rw [hausdorffMeasure_apply]
  let δ₀ : ℝ≥0∞ := ENNReal.ofReal (T.r 0 / 2)
  refine le_iSup₂_of_le δ₀ (ENNReal.ofReal_pos.mpr (half_pos (T.r_pos 0)))
    (le_iInf₂ fun t ht_cov ↦ le_iInf fun ht_diam ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
  have hδ₀_lt : δ₀ < ENNReal.ofReal (3 * T.r 0 / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [T.r_pos 0])).mpr (by linarith [T.r_pos 0])
  choose η' hη'0 hη'r hη'd using fun n ↦
    ENNReal.exists_pos_forall_mem_Icc_rpow_le_add ((ht_diam n).trans_lt hδ₀_lt)
      (ENNReal.coe_ne_zero.mpr (hε'0 n).ne') T.s
  let η : ℕ → ℝ≥0 := fun n ↦ η' n / 2
  have hη_pos : ∀ n, (0 : ℝ) < (η n : ℝ) := fun n ↦ NNReal.coe_pos.mpr (half_pos (hη'0 n))
  let V : ℕ → Set (Fin m → ℝ) := fun n ↦ Metric.thickening (η n : ℝ) (t n)
  have hV_diam_le : ∀ n, ediam (V n) ≤ ediam (t n) + η' n := fun n ↦
    (ediam_thickening_le _).trans_eq
      (by rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_div_cancel₀ _ two_ne_zero])
  have hV_diam_lt : ∀ n, ediam (V n) < ENNReal.ofReal (T.r 0) := fun n ↦
    ((hV_diam_le n).trans (hη'r n)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (T.r_pos 0)).mpr (by linarith [T.r_pos 0]))
  obtain ⟨F, hF_cov⟩ := T.isCompact_set.elim_finite_subcover V (fun _ ↦ isOpen_thickening)
    (ht_cov.trans (iUnion_mono fun n ↦ self_subset_thickening (hη_pos n) _))
  obtain ⟨K₀, hK₀⟩ := T.exists_level_subset_open (isOpen_biUnion fun _ _ ↦ isOpen_thickening) hF_cov
  have hV_dpos : ∀ n, (V n).Nonempty → 0 < (ediam (V n)).toReal := fun n hne ↦
    toReal_ediam_thickening_pos T.hm (hη_pos n) hne (hV_diam_lt n).ne_top
  have hK_ev : ∀ᶠ K in atTop, K₀ ≤ K ∧ ∀ n ∈ F, (V n).Nonempty → T.r K ≤ (ediam (V n)).toReal :=
    (Filter.eventually_ge_atTop K₀).and <| (Filter.eventually_all_finset F).mpr fun n _ ↦ by
      by_cases hne : (V n).Nonempty
      · filter_upwards [T.r_tendsto_zero.eventually (Iio_mem_nhds (hV_dpos n hne))] with K hK _
        exact hK.le
      · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hne h)
  obtain ⟨K, hK_ge, hK_r⟩ := hK_ev.exists
  have hsum1 : (1 : ℝ) ≤ ∑ n ∈ F, T.weight K (V n) :=
    T.one_le_sum_weight_of_cover ((antitone_nat_of_succ_le T.level_succ_subset hK_ge).trans hK₀)
  have hterm : ∀ n ∈ F, ENNReal.ofReal (T.weight K (V n)) ≤
      ENNReal.ofReal C * ((⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + (ε' n : ℝ≥0∞)) := by
    intro n hnF
    by_cases hne : (V n).Nonempty
    · have hne' : (t n).Nonempty := (thickening_nonempty_iff_of_pos (hη_pos n)).mp hne
      have hw := T.weight_le_const_mul_rpow hC₁_pos hC₁ (hV_dpos n hne) (hV_diam_lt n)
        (hK_r n hnF hne)
      have hpow_eq : ENNReal.ofReal ((ediam (V n)).toReal ^ T.s) = ediam (V n) ^ T.s := by
        rw [← ENNReal.ofReal_rpow_of_pos (hV_dpos n hne),
          ENNReal.ofReal_toReal (hV_diam_lt n).ne_top]
      calc ENNReal.ofReal (T.weight K (V n))
          ≤ ENNReal.ofReal C * ediam (V n) ^ T.s := by
            rw [← hpow_eq, ← ENNReal.ofReal_mul hC_pos.le]; exact ENNReal.ofReal_le_ofReal hw
        _ ≤ ENNReal.ofReal C * (ediam (t n) ^ T.s + (ε' n : ℝ≥0∞)) :=
            mul_le_mul_of_nonneg_left (hη'd n _ ⟨ediam_mono (self_subset_thickening (hη_pos n) _),
              hV_diam_le n⟩) zero_le
        _ = ENNReal.ofReal C * ((⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + (ε' n : ℝ≥0∞)) := by
            rw [ciSup_pos hne']
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, T.weight_empty, ENNReal.ofReal_zero]; exact zero_le
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C *
      ((∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + (ε : ℝ≥0∞)) :=
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (∑ n ∈ F, T.weight K (V n)) := ENNReal.ofReal_le_ofReal hsum1
      _ = ∑ n ∈ F, ENNReal.ofReal (T.weight K (V n)) :=
          ENNReal.ofReal_sum_of_nonneg fun n _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ∑ n ∈ F, ENNReal.ofReal C *
            ((⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + (ε' n : ℝ≥0∞)) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal C *
            ((∑ n ∈ F, ⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + ∑ n ∈ F, (ε' n : ℝ≥0∞)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal C *
            ((∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + ∑' n, (ε' n : ℝ≥0∞)) := by
          gcongr <;> exact sum_le_tsum F
      _ ≤ ENNReal.ofReal C *
            ((∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + (ε : ℝ≥0∞)) := by gcongr
  calc ENNReal.ofReal C⁻¹ = ENNReal.ofReal C⁻¹ * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal C⁻¹ *
          (ENNReal.ofReal C * ((∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + ε)) :=
        mul_le_mul_of_nonneg_left h1_le zero_le
    _ = (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ T.s) + ε := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
          inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one, one_mul]

end SingCantor

/-- **Schleischitz's Hausdorff dimension lower bound for inhomogeneously singular vectors** (under
standard Lean axioms): for every integer $m \ge 1$, shift vector $\bm{\gamma} \in [0, 1)^m$, and
real parameter $0 \le \kappa < m$,
\[
  m \left(\frac{m - \kappa}{m + \kappa}\right)^2 \le
    \dim_{\mathrm{H}} \mathbf{Sing}_{m,1}^{\bm{\gamma}}(\kappa).
\] -/
theorem le_dimH_inhomSingularMat_col {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    (hγ : γ ∈ unitCubeVec m) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκm : κ < m) :
    ENNReal.ofReal ((m : ℝ) * (((m : ℝ) - κ) / ((m : ℝ) + κ)) ^ 2) ≤
      dimH (inhomSingularMat m 1 γ κ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rcases hκ0.eq_or_lt with rfl | hκ_pos
  · simp [div_self hm_pos.ne', dimH_inhomSingularMat_zero_eq hm hγ]
  let τ : ℝ := κ / (m : ℝ)
  have hτ0 : 0 < τ := div_pos hκ_pos hm_pos
  have hτ1 : τ < 1 := (div_lt_one hm_pos).mpr hκm
  rw [show ((m : ℝ) - κ) / ((m : ℝ) + κ) = (1 - τ) / (1 + τ) by dsimp [τ]; field_simp [hm_pos.ne']]
  let D : ℝ := (m : ℝ) * ((1 - τ) / (1 + τ)) ^ 2
  have hD_pos : 0 < D := by
    have := sub_pos.mpr hτ1; have : 0 < 1 + τ := by linarith
    dsimp [D]; positivity
  by_contra hlt; push Not at hlt
  have hltD : dimH (inhomSingularMat m 1 γ κ) < ENNReal.ofReal D := hlt
  have hne_top : dimH (inhomSingularMat m 1 γ κ) ≠ ⊤ := hltD.ne_top
  let d : ℝ := (dimH (inhomSingularMat m 1 γ κ)).toReal
  have hd_lt : d < D := by
    rw [← ENNReal.toReal_ofReal hD_pos.le]
    exact (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top).mpr hltD
  let s : ℝ := (d + D) / 2
  have hs0 : 0 < s := by have : 0 ≤ d := ENNReal.toReal_nonneg; dsimp [s]; linarith
  let T : SingCantor m := mkSingCantor hm hγ hτ0 hτ1 hs0 (by dsimp [s]; linarith)
  let sNN : ℝ≥0 := ⟨s, hs0.le⟩
  have hμ_ne : μH[(sNN : ℝ)] T.set ≠ 0 := T.hausdorffMeasure_ne_zero
  have hs_le_E : ENNReal.ofReal s ≤ dimH T.set := by
    rw [ENNReal.ofReal_eq_coe_nnreal hs0.le]; exact le_dimH_of_hausdorffMeasure_ne_zero hμ_ne
  have hmτ : (m : ℝ) * T.τ = κ := mul_div_cancel₀ κ hm_pos.ne'
  have hE_le : dimH T.set ≤ dimH (inhomSingularMat m 1 γ κ) :=
    ((colVecEquiv m).symm.isometry.dimH_image T.set).symm.trans_le
      (dimH_mono (hmτ ▸ T.set_subset_singular))
  have hs_le_d : s ≤ d := by
    have h1 := hs_le_E.trans hE_le
    rw [← ENNReal.ofReal_toReal hne_top] at h1
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  linarith [show d < s by dsimp [s]; linarith]

/-- **Schleischitz's Hausdorff dimension lower bound for inhomogeneously singular matrices** (under
standard Lean axioms): for all integers $m, n \ge 1$, shift vector $\bm{\gamma} \in [0, 1)^m$, and
real parameter $0 \le \kappa < m / n$,
\[
  m(n - 1) + m \left(\frac{m - n\kappa}{m + n\kappa}\right)^2 \le
    \dim_{\mathrm{H}} \mathbf{Sing}_{m,n}^{\bm{\gamma}}(\kappa).
\] -/
theorem le_dimH_inhomSingularMat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {γ : Fin m → ℝ}
    (hγ : γ ∈ unitCubeVec m) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκmn : κ < (m : ℝ) / n) :
    ENNReal.ofReal ((m * (n - 1) : ℝ) +
      (m : ℝ) * (((m : ℝ) - n * κ) / ((m : ℝ) + n * κ)) ^ 2) ≤
      dimH (inhomSingularMat m n γ κ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcol := le_dimH_inhomSingularMat_col hm hγ (mul_nonneg hn_pos.le hκ0)
    (by rw [mul_comm]; exact (lt_div_iff₀ hn_pos).mp hκmn)
  have h1_nn : (0 : ℝ) ≤ (m * (n - 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr (by exact_mod_cast hn))
  have h2_nn : (0 : ℝ) ≤ (m : ℝ) * (((m : ℝ) - n * κ) / ((m : ℝ) + n * κ)) ^ 2 := by positivity
  have hpad : ENNReal.ofReal (m * (n - 1) : ℝ) = (m * (n - 1) : ℝ≥0∞) := by
    have hnat : ((m * (n - 1) : ℕ) : ℝ) = (m * (n - 1) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    rw [← hnat, ENNReal.ofReal_natCast, Nat.cast_mul, ENNReal.natCast_sub, Nat.cast_one]
  calc ENNReal.ofReal ((m * (n - 1) : ℝ) +
        (m : ℝ) * (((m : ℝ) - n * κ) / ((m : ℝ) + n * κ)) ^ 2)
      = ENNReal.ofReal ((m : ℝ) * (((m : ℝ) - n * κ) / ((m : ℝ) + n * κ)) ^ 2) +
          ENNReal.ofReal (m * (n - 1) : ℝ) := by rw [ENNReal.ofReal_add h1_nn h2_nn, add_comm]
    _ ≤ dimH (inhomSingularMat m 1 γ (n * κ)) + (m * (n - 1) : ℝ≥0∞) := by
        rw [hpad]; exact add_le_add hcol le_rfl
    _ ≤ dimH (inhomSingularMat m n γ κ) := dimH_inhomSingularMat_add_le hm hn hγ hκ0

end DiophantineApproximation
