module

public import PaperLib.Analysis.SeveralComplexVariables.QSubharmonic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Catlin–Sibony Property $(P_q)$ on Complex Inner Product Spaces

This module develops Catlin's potential-theoretic Property $(P_q)$ on subsets of complex inner
product spaces (Catlin 1984, *Trans. Amer. Math. Soc.* 282; Sibony 1987, *Duke Math. J.* 55;
Fu–Straube 2001; Straube 2010).

## Main declarations

* `Complex.HasPropertyPq` (`_def`, `_iff`, `.mono`, `hasPropertyPq_empty`, `.of_le`,
  `hasPropertyPq_iff_exists_isQSubharmonicOn`, `hasPropertyPq_iff_sumSmallestEigenvalues`):
  Catlin–Sibony Property $(P_q)$, subset monotonicity, degree hierarchy $q_1 \le q_2$, continuous
  $q$-subharmonic characterization, and Ky Fan eigenvalue-sum characterization on
  `EuclideanSpace ℂ (Fin n)`.
* `Complex.hasPropertyPq_sphere`, `Complex.hasPropertyPq_sphere_top`,
  `Complex.hasPropertyPq_sphere_fin_one`: positive witnesses on Euclidean spheres and circles.
* `Complex.not_hasPropertyPq_one_of_closedDisc_subset`,
  `Complex.not_hasPropertyPq_one_frontier_polydisc_fin_two`: obstructions to Property $(P_1)$ from
  embedded closed complex affine discs and bidisc boundaries.

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open ComplexConjugate Filter Finset InnerProductSpace Metric Set TauCeti TopologicalSpace
open scoped ContDiff Topology

namespace Complex

/-! ### Catlin–Sibony Property $(P_q)$ -/

section PropertyPq

/-- A subset `X` of a complex inner product space `V` satisfies **Catlin–Sibony Property $(P_q)$**
if for every `M > 0` there exist an open neighborhood `U ⊇ X` and a `C²` function `φ : V → ℝ` on
`U` with `0 ≤ φ ≤ 1` on `U` whose Levi-form trace on every `ℂ`-orthonormal `q`-tuple in `V` is at
least `M`. -/
def HasPropertyPq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (q : ℕ) (X : Set V) : Prop :=
  ∀ M : ℝ, 0 < M →
    ∃ (U : Set V) (φ : V → ℝ),
      IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 2 φ U ∧
      (∀ z ∈ U, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      ∀ z ∈ U, ∀ v : Fin q → V, Orthonormal ℂ v →
        M ≤ ∑ r : Fin q, (TauCeti.leviForm φ z (v r) (v r)).re

/-- Explicit unfolding of `Complex.HasPropertyPq`. -/
theorem hasPropertyPq_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (q : ℕ) (X : Set V) :
    HasPropertyPq q X =
      (∀ M : ℝ, 0 < M →
        ∃ (U : Set V) (φ : V → ℝ),
          IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 2 φ U ∧
          (∀ z ∈ U, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          ∀ z ∈ U, ∀ v : Fin q → V, Orthonormal ℂ v →
            M ≤ ∑ r : Fin q, (TauCeti.leviForm φ z (v r) (v r)).re) := by
  unfold HasPropertyPq
  rfl

/-- Characterization of `Complex.HasPropertyPq`. -/
@[simp, grind =]
theorem hasPropertyPq_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {q : ℕ} {X : Set V} :
    HasPropertyPq q X ↔
      ∀ M : ℝ, 0 < M →
        ∃ (U : Set V) (φ : V → ℝ),
          IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 2 φ U ∧
          (∀ z ∈ U, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          ∀ z ∈ U, ∀ v : Fin q → V, Orthonormal ℂ v →
            M ≤ ∑ r : Fin q, (TauCeti.leviForm φ z (v r) (v r)).re := Iff.rfl

/-- Subset monotonicity of Property $(P_q)$. -/
theorem HasPropertyPq.mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {q : ℕ} {X Y : Set V} (hYX : Y ⊆ X) (hX : HasPropertyPq q X) :
    HasPropertyPq q Y := fun M hM ↦ by
  obtain ⟨U, φ, hU, hXU, hφ, h01, hlevi⟩ := hX M hM
  exact ⟨U, φ, hU, hYX.trans hXU, hφ, h01, hlevi⟩

/-- The empty set satisfies Property $(P_q)$ at every degree `q`. -/
theorem hasPropertyPq_empty {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (q : ℕ) :
    HasPropertyPq q (∅ : Set V) := fun _ _ ↦
  ⟨∅, 0, isOpen_empty, Subset.rfl, contDiffOn_empty, fun _ hz ↦ False.elim hz,
    fun _ hz ↦ False.elim hz⟩

private lemma modAdd_injective_right {m k : ℕ} (hm : 0 < m) :
    Function.Injective (fun a : Fin m ↦ (⟨(a.val + k) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
  intro a b hab
  have heq : (a.val + k) % m = (b.val + k) % m := congrArg Fin.val hab
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : m ∣ (b.val + k) - (a.val + k) := (Nat.modEq_iff_dvd' (by omega)).1 heq
    have hdiff : (b.val + k) - (a.val + k) = b.val - a.val := by omega
    rw [hdiff] at hdvd
    have hle : m ≤ b.val - a.val := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hdvd : m ∣ (a.val + k) - (b.val + k) := (Nat.modEq_iff_dvd' (by omega)).1 heq.symm
    have hdiff : (a.val + k) - (b.val + k) = a.val - b.val := by omega
    rw [hdiff] at hdvd
    have hle : m ≤ a.val - b.val := Nat.le_of_dvd (by omega) hdvd
    omega

/-- **Degree monotonicity of Property $(P_q)$**: if `1 ≤ q₁ ≤ q₂` and `X` satisfies Property
$(P_{q_1})$, then `X` satisfies Property $(P_{q_2})$. -/
theorem HasPropertyPq.of_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hle : q₁ ≤ q₂) {X : Set V} (h : HasPropertyPq q₁ X) :
    HasPropertyPq q₂ X := fun M hM ↦ by
  have hq₂_pos : 0 < q₂ := by omega
  obtain ⟨U, φ, hU, hXU, hφ, h01, hlevi⟩ := h M hM
  refine ⟨U, φ, hU, hXU, hφ, h01, fun z hz w hw ↦ ?_⟩
  let sh (k : Fin q₂) (r : Fin q₁) : Fin q₂ := ⟨(k.val + r.val) % q₂, Nat.mod_lt _ hq₂_pos⟩
  have hsh_inj (k : Fin q₂) : Function.Injective (sh k) := by
    intro r₁ r₂ hr
    have heq : (r₁.val + k.val) % q₂ = (r₂.val + k.val) % q₂ := by
      simpa [sh, Nat.add_comm] using congrArg Fin.val hr
    have hinj := modAdd_injective_right (k := k.val) hq₂_pos
      (a₁ := ⟨r₁.val, lt_of_lt_of_le r₁.isLt hle⟩) (a₂ := ⟨r₂.val, lt_of_lt_of_le r₂.isLt hle⟩)
      (Fin.ext heq)
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  have h_each (k : Fin q₂) :
      M ≤ ∑ r : Fin q₁, (TauCeti.leviForm φ z (w (sh k r)) (w (sh k r))).re :=
    hlevi z hz (fun r ↦ w (sh k r)) (hw.comp _ (hsh_inj k))
  have hsum_k : (q₂ : ℝ) * M ≤
      ∑ k : Fin q₂, ∑ r : Fin q₁, (TauCeti.leviForm φ z (w (sh k r)) (w (sh k r))).re := by
    calc (q₂ : ℝ) * M = ∑ _k : Fin q₂, M := by simp
      _ ≤ ∑ k : Fin q₂, ∑ r : Fin q₁, (TauCeti.leviForm φ z (w (sh k r)) (w (sh k r))).re :=
          Finset.sum_le_sum fun k _ ↦ h_each k
  have hdouble :
      (∑ k : Fin q₂, ∑ r : Fin q₁, (TauCeti.leviForm φ z (w (sh k r)) (w (sh k r))).re) =
        (q₁ : ℝ) * ∑ j : Fin q₂, (TauCeti.leviForm φ z (w j) (w j)).re := by
    rw [Finset.sum_comm]
    have hinner (r : Fin q₁) :
        (∑ k : Fin q₂, (TauCeti.leviForm φ z (w (sh k r)) (w (sh k r))).re) =
          ∑ j : Fin q₂, (TauCeti.leviForm φ z (w j) (w j)).re := by
      have hbij : Function.Bijective (fun k : Fin q₂ ↦ sh k r) :=
        (Fintype.bijective_iff_injective_and_card _).2 ⟨modAdd_injective_right hq₂_pos, rfl⟩
      exact Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdouble] at hsum_k
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hq_ge : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.2 hle
  have hM_le : (q₁ : ℝ) * M ≤ (q₂ : ℝ) * M := mul_le_mul_of_nonneg_right hq_ge hM.le
  exact le_of_mul_le_mul_left (hM_le.trans hsum_k) hq₁_pos

/-- **Sibony's continuous $q$-subharmonic characterization of Property $(P_q)$**: on a
finite-dimensional complex inner product space `V` (`1 ≤ q`), `X ⊆ V` satisfies Property $(P_q)$
if and only if for every `M > 0` there exist an open set `U ⊇ X` and a `C²` function `φ : V → ℝ` on
`U` with `0 ≤ φ ≤ 1` such that `z ↦ φ z - (M / q) * ‖z‖²` is continuous $q$-subharmonic on `U`. -/
theorem hasPropertyPq_iff_exists_isQSubharmonicOn {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V] {q : ℕ} (hq : 1 ≤ q) {X : Set V} :
    HasPropertyPq q X ↔
      ∀ M : ℝ, 0 < M →
        ∃ (U : Set V) (φ : V → ℝ),
          IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 2 φ U ∧
          (∀ z ∈ U, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          IsQSubharmonicOn q (fun z ↦ φ z - (M / (q : ℝ)) * ‖z‖ ^ 2) U := by
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  refine forall₂_congr fun M _ ↦ exists_congr fun U ↦ exists_congr fun φ ↦ ?_
  refine and_congr_right fun hU ↦ and_congr_right fun _ ↦ and_congr_right fun hφ ↦
    and_congr_right fun _ ↦ ?_
  have hnorm_c2 : ContDiff ℝ 2 (fun z : V ↦ ‖z‖ ^ 2) := contDiff_norm_sq ℂ
  have hg_c2 : ContDiffOn ℝ 2 (fun z ↦ φ z - (M / (q : ℝ)) * ‖z‖ ^ 2) U :=
    hφ.sub ((hnorm_c2.const_smul (M / (q : ℝ))).contDiffOn)
  rw [isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg hU hg_c2]
  refine forall₂_congr fun z hz ↦ forall₂_congr fun v hv ↦ ?_
  have hterm (r : Fin q) :
      (TauCeti.leviForm (fun w ↦ φ w - (M / (q : ℝ)) * ‖w‖ ^ 2) z (v r) (v r)).re =
        (TauCeti.leviForm φ z (v r) (v r)).re - M / (q : ℝ) := by
    have heq_fn : (fun w ↦ φ w - (M / (q : ℝ)) * ‖w‖ ^ 2) =
        φ + (-(M / (q : ℝ))) • (fun w : V ↦ ‖w‖ ^ 2) := by
      ext w; simp [sub_eq_add_neg]
    have hsm : ContDiffAt ℝ 2 ((-(M / (q : ℝ))) • (fun w : V ↦ ‖w‖ ^ 2)) z :=
      (hnorm_c2.const_smul (-(M / (q : ℝ)))).contDiffAt
    rw [heq_fn, TauCeti.leviForm_add (hφ.contDiffAt (hU.mem_nhds hz)) hsm,
      TauCeti.leviForm_smul, TauCeti.leviForm_norm_sq]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.add_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (TauCeti.leviForm φ z (v r) (v r)).re +
      -(M / (q : ℝ)) * RCLike.re ⟪v r, v r⟫_ℂ = _
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), hv.norm_eq_one r]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hq_ne]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Ky Fan eigenvalue-sum characterization of Property $(P_q)$** on `EuclideanSpace ℂ (Fin n)`:
for `q ≤ n`, `X ⊆ ℂ^n` satisfies Property $(P_q)$ if and only if for every `M > 0` there exist
an open set `U ⊇ X` and a `C²` function `φ` on `U` with `0 ≤ φ ≤ 1` such that at every `z ∈ U`,
the sum of the `q` smallest eigenvalues of `leviFormMatrix φ z` is at least `M`. -/
theorem hasPropertyPq_iff_sumSmallestEigenvalues {n q : ℕ} (hq : q ≤ n)
    {X : Set (EuclideanSpace ℂ (Fin n))} :
    HasPropertyPq q X ↔
      ∀ M : ℝ, 0 < M →
        ∃ (U : Set (EuclideanSpace ℂ (Fin n))) (φ : EuclideanSpace ℂ (Fin n) → ℝ)
          (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U),
          X ⊆ U ∧ (∀ z ∈ U, 0 ≤ φ z ∧ φ z ≤ 1) ∧
          ∀ (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ U),
            M ≤ (isHermitian_leviFormMatrix (hφ.contDiffAt (hU.mem_nhds hz))
              ).sumSmallestEigenvalues q := by
  refine forall₂_congr fun M _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, φ, hU, hXU, hφ, h01, hlevi⟩
    refine ⟨U, φ, hU, hφ, hXU, h01, fun z hz ↦ ?_⟩
    have hH := isHermitian_leviFormMatrix (hφ.contDiffAt (hU.mem_nhds hz))
    obtain ⟨v, hv, hv_sum⟩ :=
      hH.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues (by simpa using hq)
    rw [← hv_sum]
    simp_rw [re_inner_toEuclideanLin_leviFormMatrix_apply]
    exact hlevi z hz v hv
  · rintro ⟨U, φ, hU, hφ, hXU, h01, heig⟩
    refine ⟨U, φ, hU, hXU, hφ, h01, fun z hz v hv ↦ ?_⟩
    have hH := isHermitian_leviFormMatrix (hφ.contDiffAt (hU.mem_nhds hz))
    simp_rw [← re_inner_toEuclideanLin_leviFormMatrix_apply]
    exact (heig z hz).trans (hH.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv)

end PropertyPq

/-! ### Spherical Witnesses and Embedded Complex-Disc Obstructions -/

section Witnesses

/-- Every Euclidean sphere `Metric.sphere c R` (`R > 0`) in a complex inner product space satisfies
Property $(P_q)$ for every `q ≥ 1`. -/
theorem hasPropertyPq_sphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {q : ℕ} (hq : 1 ≤ q) (c : V) {R : ℝ} (hR : 0 < R) :
    HasPropertyPq q (Metric.sphere c R) := fun M hM ↦ by
  let δ : ℝ := min ((2 * M)⁻¹) (R ^ 2 / 2)
  let g : V → ℝ := fun z ↦ ‖z - c‖ ^ 2
  let U : Set V := {z : V | R ^ 2 - δ < g z ∧ g z < R ^ 2 + δ}
  let φ : V → ℝ := fun z ↦ M * (g z - R ^ 2) + 2⁻¹
  have hg_sm : ContDiff ℝ 2 g :=
    (contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hg_sm.continuous).inter
      (isOpen_lt hg_sm.continuous continuous_const)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hsub : Metric.sphere c R ⊆ U := fun z hz ↦ by
    have hnorm : ‖z - c‖ = R := mem_sphere_iff_norm.1 hz
    exact ⟨by dsimp only [g]; rw [hnorm]; linarith, by dsimp only [g]; rw [hnorm]; linarith⟩
  have hφ_c2 : ContDiffOn ℝ 2 φ U :=
    (((hg_sm.sub contDiff_const).const_smul M).add contDiff_const).contDiffOn
  have h01 : ∀ z ∈ U, 0 ≤ φ z ∧ φ z ≤ 1 := fun z ⟨hlo, hhi⟩ ↦ by
    have hδ_le : δ ≤ (2 * M)⁻¹ := min_le_left _ _
    have hMδ : M * δ ≤ 2⁻¹ := by
      calc M * δ ≤ M * (2 * M)⁻¹ := mul_le_mul_of_nonneg_left hδ_le hM.le
        _ = 2⁻¹ := by field_simp [hM.ne']
    have h1 : -δ < g z - R ^ 2 := by linarith
    have h2 : g z - R ^ 2 < δ := by linarith
    have hlo' : -(M * δ) < M * (g z - R ^ 2) := by nlinarith
    have hhi' : M * (g z - R ^ 2) < M * δ := by nlinarith
    exact ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith⟩
  refine ⟨U, φ, hU_open, hsub, hφ_c2, h01, fun z _ v hv ↦ ?_⟩
  have hg_levi (w : V) : (TauCeti.leviForm g z w w).re = ‖w‖ ^ 2 := by
    have hsh : ContDiff ℂ 2 (fun x : V ↦ x - c) := contDiff_id.sub contDiff_const
    have hfd : HasFDerivAt (fun x : V ↦ x - c) (ContinuousLinearMap.id ℂ V) z :=
      (hasFDerivAt_id z).sub_const c
    have hcomp := TauCeti.leviForm_comp_apply (f := fun y : V ↦ ‖y‖ ^ 2)
      (g := fun x : V ↦ x - c) (b := z)
      ((contDiff_norm_sq ℂ : ContDiff ℝ 2 _).contDiffAt) hsh.contDiffAt w w
    rw [hfd.fderiv, ContinuousLinearMap.id_apply, TauCeti.leviForm_norm_sq] at hcomp
    change (TauCeti.leviForm ((fun y : V ↦ ‖y‖ ^ 2) ∘ fun x : V ↦ x - c) z w w).re = ‖w‖ ^ 2
    rw [hcomp]
    change RCLike.re ⟪w, w⟫_ℂ = ‖w‖ ^ 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) w
  have hφ_levi (r : Fin q) : (TauCeti.leviForm φ z (v r) (v r)).re = M := by
    have hconst : ContDiff ℝ 2 (fun _ : V ↦ -M * R ^ 2 + (2 : ℝ)⁻¹) := contDiff_const
    have hfn : φ = M • g + fun _ : V ↦ -M * R ^ 2 + (2 : ℝ)⁻¹ := by
      ext x; dsimp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsm : ContDiffAt ℝ 2 (M • g) z := (hg_sm.const_smul M).contDiffAt
    rw [hfn, TauCeti.leviForm_add hsm hconst.contDiffAt, TauCeti.leviForm_smul]
    have h0 : TauCeti.leviForm (fun _ : V ↦ -M * R ^ 2 + (2 : ℝ)⁻¹) z = 0 := by
      ext w₁ w₂
      apply Complex.ext
      · simp
      · simp
    rw [h0, add_zero]
    simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hg_levi (v r), hv.norm_eq_one r]
    ring
  simp_rw [hφ_levi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.2 hq
  nlinarith

/-- Top-degree Property $(P_n)$ holds on every sphere `Metric.sphere c R` (`R > 0`, `1 ≤ n`) in
`EuclideanSpace ℂ (Fin n)`. -/
theorem hasPropertyPq_sphere_top {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℂ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    HasPropertyPq n (Metric.sphere c R) :=
  hasPropertyPq_sphere hn c hR

/-- On `EuclideanSpace ℂ (Fin 1)`, every circle `Metric.sphere c R` (`R > 0`) satisfies Property
$(P_1)$. -/
theorem hasPropertyPq_sphere_fin_one (c : EuclideanSpace ℂ (Fin 1)) {R : ℝ} (hR : 0 < R) :
    HasPropertyPq 1 (Metric.sphere c R) :=
  hasPropertyPq_sphere le_rfl c hR

/-- **Analytic-disc obstruction to Property $(P_1)$**: if `X ⊆ V` contains an embedded closed
complex affine disc `{c + ζ • v | ‖ζ‖ ≤ r}` of positive radius `r > 0` along a unit vector `v`
(`‖v‖ = 1`), then `X` fails Property $(P_1)`. -/
theorem not_hasPropertyPq_one_of_closedDisc_subset {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {X : Set V}
    {c v : V} {r : ℝ} (hr : 0 < r) (hv : ‖v‖ = 1)
    (hdisc : (fun ζ : ℂ ↦ c + ζ • v) '' Metric.closedBall (0 : ℂ) r ⊆ X) :
    ¬ HasPropertyPq 1 X := by
  intro hP
  let M : ℝ := 2 / r ^ 2
  have hM : 0 < M := by positivity
  obtain ⟨U, φ, hU, hXU, hφ, h01, hlevi⟩ := hP M hM
  have hv_orth : Orthonormal ℂ (fun _ : Fin 1 ↦ v) :=
    orthonormal_iff_ite.2 fun i j ↦ by
      obtain rfl : i = j := Subsingleton.elim i j
      simp [hv]
  have hφ_v (z : V) (hz : z ∈ U) : M ≤ (TauCeti.leviForm φ z v v).re := by
    simpa using hlevi z hz (fun _ ↦ v) hv_orth
  let ι : ℂ → V := fun ζ ↦ c + ζ • v
  let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hι_fd (ζ : ℂ) : HasFDerivAt ι L ζ := by
    rw [show ι = (fun _ : ℂ ↦ c) + L from funext fun w ↦ by simp [ι, L]]
    simpa using (hasFDerivAt_const c ζ).add L.hasFDerivAt
  have hι_sm : ContDiff ℂ 2 ι := contDiff_const.add L.contDiff
  let W : Set ℂ := ι ⁻¹' U
  have hW_open : IsOpen W := hU.preimage hι_sm.continuous
  have hcb_W : Metric.closedBall (0 : ℂ) r ⊆ W := fun ζ hζ ↦
    hXU (hdisc (mem_image_of_mem ι hζ))
  let g : ℂ → ℝ := fun ζ ↦ φ (ι ζ) - M * ‖ζ‖ ^ 2
  have hg_c2 : ContDiffOn ℝ 2 g W :=
    (hφ.comp (hι_sm.restrict_scalars ℝ).contDiffOn (mapsTo_preimage ι U)).sub
      ((contDiff_norm_sq ℂ : ContDiff ℝ 2 _).const_smul M).contDiffOn
  have hg_psh : IsPlurisubharmonicOn (fun ζ ↦ (g ζ : EReal)) W := by
    rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hW_open hg_c2]
    intro ζ hζ ξ
    have hcomp := TauCeti.leviForm_comp_apply (f := φ) (g := ι) (b := ζ)
      (hφ.contDiffAt (hU.mem_nhds hζ)) hι_sm.contDiffAt ξ ξ
    rw [(hι_fd ζ).fderiv] at hcomp
    have hLξ : L ξ = ξ • v := by simp [L]
    rw [hLξ, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply] at hcomp
    have hre_comp : (TauCeti.leviForm (φ ∘ ι) ζ ξ ξ).re =
        ‖ξ‖ ^ 2 * (TauCeti.leviForm φ (ι ζ) v v).re := by
      rw [hcomp]
      have hzz : ξ * (conj ξ * TauCeti.leviForm φ (ι ζ) v v) =
          ((‖ξ‖ ^ 2 : ℝ) : ℂ) * TauCeti.leviForm φ (ι ζ) v v := by
        calc ξ * (conj ξ * TauCeti.leviForm φ (ι ζ) v v)
            = (ξ * conj ξ) * TauCeti.leviForm φ (ι ζ) v v := (mul_assoc _ _ _).symm
          _ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * TauCeti.leviForm φ (ι ζ) v v := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change (ξ • (conj ξ • TauCeti.leviForm φ (ι ζ) v v)).re = _
      simp only [smul_eq_mul, hzz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hfn : g = (φ ∘ ι) + (-M) • fun w : ℂ ↦ ‖w‖ ^ 2 := by
      ext w; simp [g, sub_eq_add_neg]
    have hsm_neg : ContDiffAt ℝ 2 ((-M) • fun w : ℂ ↦ ‖w‖ ^ 2) ζ :=
      ((contDiff_norm_sq ℂ : ContDiff ℝ 2 _).const_smul (-M)).contDiffAt
    rw [hfn, TauCeti.leviForm_add
        ((hφ.contDiffAt (hU.mem_nhds hζ)).comp ζ (hι_sm.restrict_scalars ℝ).contDiffAt) hsm_neg,
      TauCeti.leviForm_smul, TauCeti.leviForm_norm_sq]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.add_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_comp]
    change ‖ξ‖ ^ 2 * (TauCeti.leviForm φ (ι ζ) v v).re + -M * RCLike.re ⟪ξ, ξ⟫_ℂ ≥ 0
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
    nlinarith [hφ_v (ι ζ) hζ, sq_nonneg ‖ξ‖]
  have h0W : (0 : ℂ) ∈ W := hcb_W (mem_closedBall_self hr.le)
  have hdisc_W : (fun ζ : ℂ ↦ (0 : ℂ) + ζ • (r : ℂ)) '' Metric.closedBall (0 : ℂ) 1 ⊆ W := by
    rintro _ ⟨ζ, hζ, rfl⟩
    apply hcb_W
    rw [mem_closedBall_zero_iff] at hζ ⊢
    simp only [zero_add, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith
  have hbd (θ : ℝ) (_hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi)) :
      (g ((0 : ℂ) + circleMap 0 1 θ • (r : ℂ)) : EReal) ≤ ((-1 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    set ζ := (0 : ℂ) + circleMap 0 1 θ • (r : ℂ)
    have hζ_norm : ‖ζ‖ = r := by
      simp [ζ, norm_circleMap_zero, abs_of_pos hr]
    have hζ_W : ζ ∈ W :=
      hdisc_W ⟨circleMap 0 1 θ, sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ),
        rfl⟩
    have hφ_le : φ (ι ζ) ≤ 1 := (h01 (ι ζ) hζ_W).2
    have hMr : M * ‖ζ‖ ^ 2 = 2 := by
      rw [hζ_norm]; dsimp only [M]; field_simp [hr.ne']
    dsimp only [g]
    linarith
  have hle := hg_psh.le_of_forall_circle_le h0W hdisc_W hbd
  rw [EReal.coe_le_coe_iff] at hle
  have hg0 : 0 ≤ g 0 := by
    have hφ0 : 0 ≤ φ c := (h01 c (by simpa [W, ι] using h0W)).1
    simpa [g, ι] using hφ0
  linarith

/-- **Bidisc boundary obstruction**: for every center `c : EuclideanSpace ℂ (Fin 2)` and radius
`R > 0`, the boundary of the open bidisc `{z | ‖z₀ - c₀‖ < R ∧ ‖z₁ - c₁‖ < R}` fails Property
$(P_1)`. -/
theorem not_hasPropertyPq_one_frontier_polydisc_fin_two
    (c : EuclideanSpace ℂ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    ¬ HasPropertyPq 1
      (frontier {z : EuclideanSpace ℂ (Fin 2) |
        ‖z.ofLp 0 - c.ofLp 0‖ < R ∧ ‖z.ofLp 1 - c.ofLp 1‖ < R}) := by
  let P : Set (EuclideanSpace ℂ (Fin 2)) :=
    {z | ‖z.ofLp 0 - c.ofLp 0‖ < R ∧ ‖z.ofLp 1 - c.ofLp 1‖ < R}
  have hP_open : IsOpen P := by
    have hc0 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z.ofLp 0 - c.ofLp 0‖ :=
      ((PiLp.continuous_apply 2 _ 0).sub continuous_const).norm
    have hc1 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z.ofLp 1 - c.ofLp 1‖ :=
      ((PiLp.continuous_apply 2 _ 1).sub continuous_const).norm
    exact (isOpen_lt hc0 continuous_const).inter (isOpen_lt hc1 continuous_const)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let p : EuclideanSpace ℂ (Fin 2) := c + (R : ℂ) • e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine not_hasPropertyPq_one_of_closedDisc_subset (c := p) (v := e₀) (r := R / 2)
    (half_pos hR) he₀_norm ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [mem_closedBall_zero_iff] at hζ
  rw [frontier, hP_open.interior_eq]
  refine ⟨?_, ?_⟩
  · rw [mem_closure_iff_seq_limit]
    let seq (k : ℕ) : EuclideanSpace ℂ (Fin 2) :=
      c + (((1 - ((k : ℝ) + 2)⁻¹) * R : ℝ) : ℂ) • e₁ + ζ • e₀
    refine ⟨seq, fun k ↦ ?_, ?_⟩
    · have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have ht_nn : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ := by
        have : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      have ht_lt : 1 - ((k : ℝ) + 2)⁻¹ < 1 := sub_lt_self 1 (inv_pos.2 hk_pos)
      refine ⟨?_, ?_⟩
      · have h0 : (seq k).ofLp 0 - c.ofLp 0 = ζ := by
          simp [seq, e₀, e₁]
        rw [h0]; linarith
      · have h1 : (seq k).ofLp 1 - c.ofLp 1 = (((1 - ((k : ℝ) + 2)⁻¹) * R : ℝ) : ℂ) := by
          simp [seq, e₀, e₁]
        rw [h1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht_nn hR.le)]
        nlinarith
    · have hlim_t : Tendsto (fun k : ℕ ↦ (((1 - ((k : ℝ) + 2)⁻¹) * R : ℝ) : ℂ))
          atTop (𝓝 (R : ℂ)) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hreal : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * R) atTop (𝓝 R) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const R
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa [seq, p] using ((tendsto_const_nhds.add (hlim_t.smul_const e₁)).add tendsto_const_nhds)
  · intro hmem
    have h1 : (p + ζ • e₀).ofLp 1 - c.ofLp 1 = (R : ℂ) := by
      simp [p, e₀, e₁]
    have hlt := hmem.2
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hR.le] at hlt
    exact lt_irrefl R hlt

end Witnesses

end Complex
