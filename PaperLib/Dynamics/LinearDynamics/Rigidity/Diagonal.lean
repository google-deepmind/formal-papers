module

public import PaperLib.Dynamics.LinearDynamics.Rigidity.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Linear Dynamics: Countable Tori, Diagonal Rigidity, and Real Rotation-Dilation Blocks

This module develops simultaneous return on countable tori, recurrence, rigidity, uniform rigidity,
and point-spectrum properties for diagonal operators on sequence spaces $\ell^p(\iota, \mathbb{K})$,
together with the algebra of real $2 \times 2$ rotation-dilation blocks representing multiplication
by $a + b i$:

1. **Simultaneous return on countable tori**: for any countable family $u : \iota \to \mathbb{T}$ in
   `Circle`, sequential compactness of the countable product $\mathbb{T}^\iota$ yields a strictly
   increasing sequence $n_k \ge 1$ such that $(u_i)^{n_k} \to 1$ for every $i \in \iota$.
2. **Diagonal operators on $\ell^p(\iota, \mathbb{K})$**:
   - Unimodular diagonal multipliers (`∀ i, ‖d i‖ = 1`) on $\ell^p(\iota, \mathbb{C})$ for
     countable $\iota$ and $1 \le p < \infty$ are rigid
     (`lp.isRigidCLM_diagonalCLM_of_norm_eq_one`).
   - For nonempty $\iota$, constant-modulus diagonal multipliers (`∀ i, ‖d i‖ = R` with $R > 0$) on
     $\ell^p(\iota, \mathbb{C})$ ($1 \le p < \infty$, countable $\iota$) are recurrent or rigid if
     and only if $R = 1$ (`lp.isRecurrentCLM_diagonalCLM_iff_norm_eq_one`,
     `lp.isRigidCLM_diagonalCLM_iff_norm_eq_one`).
   - Exact characterizations of uniform rigidity (`lp.isUniformlyRigidCLM_diagonalCLM_iff`) and
     point spectrum (`lp.hasEigenvalue_diagonalCLM_iff`).
3. **Real $2 \times 2$ rotation-dilation blocks**:
   - `Dynamics.realTwoByTwoRotBlock a b` representing
     $\begin{pmatrix} a & b \\ -b & a \end{pmatrix}$ with addition, subtraction, scalar
     multiplication, multiplication, and complex-power formula `Dynamics.realTwoByTwoRotBlock_pow`.
4. **Concrete `[Nontrivial]` witnesses**: dyadic root-of-unity separation of rigidity and recurrence
   from uniform rigidity on `lp (fun _ : ℕ ↦ ℂ) 2`, and the $\pi/2$-rotation witness on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Countable torus return**: `Dynamics.exists_strictMono_circle_pow_tendsto_one`.
- **Sequence-space diagonal operators**: `lp.diagonalCLM_sub`, `lp.diagonalCLM_pow`,
  `lp.isRigidCLM_diagonalCLM_of_norm_eq_one`, `lp.eq_one_of_isRecurrentCLM_diagonalCLM`,
  `lp.isRecurrentCLM_diagonalCLM_iff_norm_eq_one`, `lp.isRigidCLM_diagonalCLM_iff_norm_eq_one`,
  `lp.isUniformlyRigidCLM_diagonalCLM_iff`, `lp.hasEigenvalue_diagonalCLM_iff`.
- **Real $2 \times 2$ rotation-dilation blocks**: `Dynamics.realTwoByTwoRotBlock`,
  `Dynamics.realTwoByTwoRotBlock_def`, `Dynamics.realTwoByTwoRotBlock_add`,
  `Dynamics.realTwoByTwoRotBlock_sub`, `Dynamics.realTwoByTwoRotBlock_smul`,
  `Dynamics.realTwoByTwoRotBlock_mul`, `Dynamics.realTwoByTwoRotBlock_pow`.
- **Concrete witnesses**: `Dynamics.exists_nontrivial_lp_diagonal_rigidity_witness`,
  `Dynamics.exists_nontrivial_realTwoByTwoRotBlock_rigid_witness`.

## References

* Otmane Benchiheb, Fatimaezzahra Sadek, Mohamed Amouch, *On super-rigid and uniformly
  super-rigid operators*, arXiv:2108.01424 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped lp ENNReal Topology InnerProductSpace

namespace Dynamics

section CountableTorusReturn

private lemma exists_strictMono_pow_tendsto_one_of_compact_firstCountable {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [FirstCountableTopology G] (g : G) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      Filter.Tendsto (fun k ↦ g ^ n k) Filter.atTop (nhds 1) := by
  obtain ⟨a, _, φ, hφ, hlim⟩ :=
    isSeqCompact_univ (x := fun m : ℕ ↦ g ^ m) (fun _ ↦ Set.mem_univ _)
  obtain ⟨V, hV⟩ := (nhds (1 : G)).exists_antitone_basis
  have hstep : ∀ k M : ℕ, ∃ d : ℕ, M < d ∧ g ^ d ∈ V k := fun k M ↦ by
    have hcont : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    have hpre : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' V k ∈ nhds (a, a) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa only [mul_inv_cancel] using hV.mem k)
    obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.inter_mem hW₁ hW₂))
    obtain ⟨J₂, hJ₂⟩ :=
      Filter.eventually_atTop.mp (hφ.tendsto_atTop (Filter.eventually_gt_atTop (φ J₁ + M)))
    let j₂ : ℕ := max (J₁ + 1) J₂
    have hj₁_le : φ J₁ ≤ φ j₂ := hφ.monotone (Nat.le_succ J₁ |>.trans (le_max_left _ _))
    have hgt : φ J₁ + M < φ j₂ := hJ₂ j₂ (le_max_right _ _)
    refine ⟨φ j₂ - φ J₁, by omega, ?_⟩
    have hmem₁ : (g ^ φ j₂, g ^ φ J₁) ∈ W₁ ×ˢ W₂ :=
      ⟨(hJ₁ j₂ (Nat.le_succ J₁ |>.trans (le_max_left _ _))).1, (hJ₁ J₁ le_rfl).2⟩
    have hprod : g ^ φ j₂ * (g ^ φ J₁)⁻¹ ∈ V k := hsub hmem₁
    have hpow_eq : g ^ (φ j₂ - φ J₁) = g ^ φ j₂ * (g ^ φ J₁)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← pow_add, Nat.sub_add_cancel hj₁_le]
    rwa [hpow_eq]
  choose step hstep_lt hstep_mem using hstep
  let n : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev ↦ step (k + 1) prev)
  have hn_strict : StrictMono n :=
    strictMono_nat_of_lt_succ fun k ↦ hstep_lt (k + 1) (n k)
  have hn_pos : ∀ k : ℕ, 1 ≤ n k := fun k ↦
    (Nat.succ_le_of_lt (hstep_lt 0 0)).trans (hn_strict.monotone (Nat.zero_le k))
  have hn_mem : ∀ k : ℕ, g ^ n k ∈ V k := fun k ↦ by
    cases k with
    | zero => exact hstep_mem 0 0
    | succ k => exact hstep_mem (k + 1) (n k)
  refine ⟨n, hn_strict, hn_pos, ?_⟩
  rw [hV.tendsto_right_iff]
  intro k _
  filter_upwards [Filter.eventually_ge_atTop k] with m hm
  exact hV.antitone hm (hn_mem m)

/-- Simultaneous return on a countable torus: for any countable family $u : \iota \to \mathbb{T}$ in
`Circle`, there exists a strictly increasing sequence $n : \mathbb{N} \to \mathbb{N}$ with
$n_k \ge 1$ such that $(u_i)^{n_k} \to 1$ in $\mathbb{C}$ for every $i \in \iota$. -/
theorem exists_strictMono_circle_pow_tendsto_one {ι : Type*} [Countable ι] (u : ι → Circle) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      ∀ i : ι, Filter.Tendsto (fun k ↦ (u i : ℂ) ^ n k) Filter.atTop (nhds 1) := by
  obtain ⟨n, hn, hpos, hlim⟩ :=
    exists_strictMono_pow_tendsto_one_of_compact_firstCountable (G := ι → Circle) u
  refine ⟨n, hn, hpos, fun i ↦ ?_⟩
  have hcoord : Filter.Tendsto (fun k ↦ (u ^ n k) i) Filter.atTop (nhds ((1 : ι → Circle) i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlim
  have hi : Filter.Tendsto (fun k ↦ ((u ^ n k) i : ℂ)) Filter.atTop
      (nhds (((1 : ι → Circle) i : Circle) : ℂ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hcoord
  simpa only [Pi.pow_apply, Circle.coe_pow, Pi.one_apply, Circle.coe_one] using hi

end CountableTorusReturn

end Dynamics

namespace lp

section DiagonalAlgebra

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Subtracting bounded scalar families subtracts their diagonal multipliers. -/
@[scoped simp]
theorem diagonalCLM_sub (d e : ℓ^∞(ι, 𝕜)) :
    diagonalCLM (p := p) (d - e) = diagonalCLM d - diagonalCLM e := by
  ext x i
  simp [sub_mul]

/-- The $m$-th operator power of a diagonal multiplier is the diagonal multiplier of $d^m$. -/
@[scoped simp]
theorem diagonalCLM_pow (d : ℓ^∞(ι, 𝕜)) (m : ℕ) :
    (diagonalCLM (p := p) d) ^ m = diagonalCLM (p := p) (d ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, diagonalCLM_one]
    rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, diagonalCLM_mul]
    rfl

end DiagonalAlgebra

section DiagonalRigidity

open Dynamics

/-- For a countable index type $\iota$ and $1 \le p < \infty$, every unimodular diagonal operator
`lp.diagonalCLM d` (`∀ i, ‖d i‖ = 1`) on $\ell^p(\iota, \mathbb{C})$ is rigid. -/
theorem isRigidCLM_diagonalCLM_of_norm_eq_one {ι : Type*} [Countable ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {d : ℓ^∞(ι, ℂ)} (hd : ∀ i : ι, ‖d i‖ = 1) :
    IsRigidCLM (diagonalCLM (p := p) d) := by
  classical
  let u : ι → Circle := fun i ↦ ⟨d i, mem_sphere_zero_iff_norm.mpr (hd i)⟩
  obtain ⟨n, hn, _, hlim⟩ := exists_strictMono_circle_pow_tendsto_one u
  refine isRigidCLM_iff.mpr ⟨n, hn, fun x ↦ ?_⟩
  have hbdd : ∀ k : ℕ, ‖(diagonalCLM (p := p) d) ^ n k‖ ≤ 1 := fun k ↦ by
    rw [diagonalCLM_pow, norm_diagonalCLM]
    refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
    simp [hd i]
  refine lp.tendsto_apply_of_tendsto_apply_single (g := ContinuousLinearMap.id ℂ ℓ^p(ι, ℂ))
    hp (Filter.Eventually.of_forall hbdd) (fun i a ↦ ?_) x
  have hmul : Filter.Tendsto (fun k ↦ (d i) ^ n k * a) Filter.atTop (nhds a) := by
    simpa only [one_mul] using (hlim i).mul_const a
  have hsingle : Filter.Tendsto
      (fun k ↦ lp.single (E := fun _ : ι ↦ ℂ) p i ((d i) ^ n k * a))
      Filter.atTop (nhds (lp.single (E := fun _ : ι ↦ ℂ) p i a)) :=
    (lp.isometry_single i).continuous.continuousAt.tendsto.comp hmul
  refine hsingle.congr fun k ↦ ?_
  rw [diagonalCLM_pow, diagonalCLM_single]
  simp

private lemma norm_diagonalCLM_pow_apply_of_norm_eq {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d : ℓ^∞(ι, ℂ)} {R : ℝ} (hR : 0 ≤ R) (hd : ∀ i : ι, ‖d i‖ = R) (m : ℕ) (x : ℓ^p(ι, ℂ)) :
    ‖((diagonalCLM (p := p) d) ^ m) x‖ = R ^ m * ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hcoord : ∀ i : ι,
      ‖(((diagonalCLM (p := p) d) ^ m) x) i‖ = ‖(((R ^ m : ℝ) : ℂ) • x) i‖ := fun i ↦ by
    rw [diagonalCLM_pow, diagonalCLM_apply, FunLike.coe_pow, Pi.pow_apply, norm_mul, norm_pow,
      hd i, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hR m)]
  have heq : ‖((diagonalCLM (p := p) d) ^ m) x‖ = ‖((R ^ m : ℝ) : ℂ) • x‖ :=
    le_antisymm (lp.norm_mono hp0 fun i ↦ (hcoord i).le)
      (lp.norm_mono hp0 fun i ↦ (hcoord i).ge)
  rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR m)]

private lemma exists_norm_mem_Ioo_pow_of_isRecurrentCLM {ι : Type*} [Nonempty ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℓ^∞(ι, ℂ)} {R a b : ℝ} (hR : 0 ≤ R)
    (hd : ∀ i : ι, ‖d i‖ = R) (hrec : IsRecurrentCLM (diagonalCLM (p := p) d))
    (ha : 0 < a) (hab : a < b) :
    ∃ (n : ℕ) (t : ℝ), 1 ≤ n ∧ a < t ∧ t < b ∧ a < R ^ n * t ∧ R ^ n * t < b := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e₀ : ℓ^p(ι, ℂ) := lp.single p i₀ (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single hp_pos]
  let U : Set ℓ^p(ι, ℂ) := {x | a < ‖x‖ ∧ ‖x‖ < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let c : ℝ := (a + b) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_mem : ((c : ℂ) • e₀) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, he₀, mul_one]
    exact ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  obtain ⟨n, hn, x, hxU, hTxU⟩ :=
    isRecurrentCLM_iff_exists.mp hrec U hU_open ⟨(c : ℂ) • e₀, hc_mem⟩
  dsimp only [U] at hxU hTxU
  rw [Set.mem_ofPred_eq] at hxU
  rw [Set.mem_ofPred_eq, norm_diagonalCLM_pow_apply_of_norm_eq hR hd n x] at hTxU
  exact ⟨n, ‖x‖, hn, hxU.1, hxU.2, hTxU.1, hTxU.2⟩

/-- For a nonempty index type $\iota$ and $1 \le p \le \infty$, if `lp.diagonalCLM d` is recurrent
and every entry of $d$ has modulus $R > 0$, then $R = 1$. -/
theorem eq_one_of_isRecurrentCLM_diagonalCLM {ι : Type*} [Nonempty ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℓ^∞(ι, ℂ)} {R : ℝ} (hR : 0 < R)
    (hd : ∀ i : ι, ‖d i‖ = R) (hrec : IsRecurrentCLM (diagonalCLM (p := p) d)) :
    R = 1 := by
  rcases lt_trichotomy R 1 with hlt | rfl | hgt
  · obtain ⟨n, t, hn, ht1, ht2, hRn1, _⟩ :=
      exists_norm_mem_Ioo_pow_of_isRecurrentCLM hR.le hd hrec hR hlt
    have hpow_le : R ^ n ≤ R := by
      simpa only [pow_one] using pow_le_pow_of_le_one hR.le hlt.le hn
    have hlt_R : R ^ n * t < R :=
      (mul_le_mul_of_nonneg_right hpow_le (hR.trans ht1).le).trans_lt
        (by simpa only [mul_one] using mul_lt_mul_of_pos_left ht2 hR)
    linarith
  · rfl
  · obtain ⟨n, t, hn, ht1, _, _, hRn2⟩ :=
      exists_norm_mem_Ioo_pow_of_isRecurrentCLM hR.le hd hrec zero_lt_one hgt
    have hpow_ge : R ≤ R ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ hgt.le hn
    have hgt_R : R < R ^ n * t :=
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left ht1 hR : R < R * t).trans_le
        (mul_le_mul_of_nonneg_right hpow_ge (zero_lt_one.trans ht1).le)
    linarith

/-- For a countable nonempty index type $\iota$ and $1 \le p < \infty$, a constant-modulus diagonal
operator `lp.diagonalCLM d` (`∀ i, ‖d i‖ = R` with $R > 0$) on $\ell^p(\iota, \mathbb{C})$ is
recurrent if and only if $R = 1$. -/
theorem isRecurrentCLM_diagonalCLM_iff_norm_eq_one {ι : Type*} [Countable ι] [Nonempty ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {d : ℓ^∞(ι, ℂ)} {R : ℝ} (hR : 0 < R)
    (hd : ∀ i : ι, ‖d i‖ = R) :
    IsRecurrentCLM (diagonalCLM (p := p) d) ↔ R = 1 :=
  ⟨eq_one_of_isRecurrentCLM_diagonalCLM hR hd,
    fun hR1 ↦ (isRigidCLM_diagonalCLM_of_norm_eq_one hp (hR1 ▸ hd)).isRecurrentCLM⟩

/-- For a countable nonempty index type $\iota$ and $1 \le p < \infty$, a constant-modulus diagonal
operator `lp.diagonalCLM d` (`∀ i, ‖d i‖ = R` with $R > 0$) on $\ell^p(\iota, \mathbb{C})$ is
rigid if and only if $R = 1$. -/
theorem isRigidCLM_diagonalCLM_iff_norm_eq_one {ι : Type*} [Countable ι] [Nonempty ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {d : ℓ^∞(ι, ℂ)} {R : ℝ} (hR : 0 < R)
    (hd : ∀ i : ι, ‖d i‖ = R) :
    IsRigidCLM (diagonalCLM (p := p) d) ↔ R = 1 :=
  ⟨fun h ↦ eq_one_of_isRecurrentCLM_diagonalCLM hR hd h.isRecurrentCLM,
    fun hR1 ↦ isRigidCLM_diagonalCLM_of_norm_eq_one hp (hR1 ▸ hd)⟩

/-- Uniform-rigidity characterization of `lp.diagonalCLM d` on $\ell^p(\iota, \mathbb{K})$
($1 \le p \le \infty$): `lp.diagonalCLM d` is uniformly rigid if and only if there exists a
strictly increasing sequence $n_k \ge 1$ such that $\sup_{i \in \iota} \|d_i^{n_k} - 1\| \to 0$. -/
theorem isUniformlyRigidCLM_diagonalCLM_iff {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (d : ℓ^∞(ι, 𝕜)) :
    IsUniformlyRigidCLM (diagonalCLM (p := p) d) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
        ∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ i : ι, ‖d i ^ n k - 1‖ ≤ ε := by
  have hnorm_eq : ∀ m : ℕ,
      ‖(diagonalCLM (p := p) d) ^ m - ContinuousLinearMap.id 𝕜 ℓ^p(ι, 𝕜)‖ = ‖d ^ m - 1‖ :=
    fun m ↦ by rw [diagonalCLM_pow, ← diagonalCLM_one, ← diagonalCLM_sub, norm_diagonalCLM]
  constructor
  · intro hT
    obtain ⟨n, hn, hpos, hlim⟩ := hT.exists_strictMono_pos
    refine ⟨n, hn, hpos, fun ε hε ↦ ?_⟩
    have hev := (Metric.tendsto_nhds.mp hlim ε hε)
    filter_upwards [hev] with k hk i
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hnorm_eq] at hk
    have hi : ‖(d ^ n k - 1) i‖ ≤ ‖d ^ n k - 1‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (d ^ n k - 1) i
    simpa only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_pow, Pi.pow_apply,
      FunLike.coe_one, Pi.one_apply] using hi.trans hk.le
  · rintro ⟨n, hn, _, hbound⟩
    refine isUniformlyRigidCLM_iff.mpr ⟨n, hn, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    filter_upwards [hbound (ε / 2) (half_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hnorm_eq]
    have hle : ‖d ^ n k - 1‖ ≤ ε / 2 := by
      refine lp.norm_le_of_forall_le (half_pos hε).le fun i ↦ ?_
      simpa only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_pow, Pi.pow_apply,
        FunLike.coe_one, Pi.one_apply] using hk i
    exact hle.trans_lt (half_lt_self hε)

/-- Point-spectrum characterization of `lp.diagonalCLM d` on $\ell^p(\iota, \mathbb{K})$
($1 \le p \le \infty$): a scalar $\mu \in \mathbb{K}$ is an eigenvalue of `lp.diagonalCLM d` if and
only if $\mu$ belongs to `Set.range d`. -/
theorem hasEigenvalue_diagonalCLM_iff {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (d : ℓ^∞(ι, 𝕜)) (μ : 𝕜) :
    Module.End.HasEigenvalue (diagonalCLM (p := p) d).toLinearMap μ ↔ μ ∈ Set.range d := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  constructor
  · intro hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hex : ∃ i : ι, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx.2 (lp.ext (funext hall))
    obtain ⟨i, hxi⟩ := hex
    have happ := congrArg (fun y : ℓ^p(ι, 𝕜) ↦ y i) (show diagonalCLM d x = μ • x from
      hx.apply_eq_smul)
    simp only [diagonalCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at happ
    exact ⟨i, mul_right_cancel₀ hxi happ⟩
  · rintro ⟨i, rfl⟩
    let v : ℓ^p(ι, 𝕜) := lp.single p i (1 : 𝕜)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm : ‖v‖ = 0 := by simp [h0]
      rw [lp.norm_single hp_pos, norm_one] at hnorm
      exact one_ne_zero hnorm
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    change diagonalCLM d v = d i • v
    simp [v, diagonalCLM_single, ← lp.single_smul]

private lemma adjoint_diagonalCLM {ι 𝕜 : Type*} [RCLike 𝕜] (d : ℓ^∞(ι, 𝕜)) :
    (diagonalCLM (p := 2) d).adjoint = diagonalCLM (p := 2) (star d) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [diagonalCLM_apply, diagonalCLM_apply, lp.star_apply, ← smul_eq_mul, ← smul_eq_mul,
    inner_smul_left, inner_smul_right, RCLike.star_def, RCLike.conj_conj]

end DiagonalRigidity

end lp

namespace Dynamics

section RealTwoByTwoRotBlock

/-- The real $2 \times 2$ rotation-dilation matrix block $\begin{pmatrix} a & b \\ -b & a
\end{pmatrix}$ representing multiplication by $a + b i$. -/
def realTwoByTwoRotBlock (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then -b else a)

/-- Definitional equality for `Dynamics.realTwoByTwoRotBlock`. -/
lemma realTwoByTwoRotBlock_def (a b : ℝ) :
    realTwoByTwoRotBlock a b =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then a else b)
        else (if j = 0 then -b else a) :=
  rfl

/-- Top-left `(0, 0)` entry of `Dynamics.realTwoByTwoRotBlock`. -/
@[simp, grind =]
lemma realTwoByTwoRotBlock_zero_zero (a b : ℝ) : realTwoByTwoRotBlock a b 0 0 = a := rfl

/-- Top-right `(0, 1)` entry of `Dynamics.realTwoByTwoRotBlock`. -/
@[simp, grind =]
lemma realTwoByTwoRotBlock_zero_one (a b : ℝ) : realTwoByTwoRotBlock a b 0 1 = b := rfl

/-- Bottom-left `(1, 0)` entry of `Dynamics.realTwoByTwoRotBlock`. -/
@[simp, grind =]
lemma realTwoByTwoRotBlock_one_zero (a b : ℝ) : realTwoByTwoRotBlock a b 1 0 = -b := rfl

/-- Bottom-right `(1, 1)` entry of `Dynamics.realTwoByTwoRotBlock`. -/
@[simp, grind =]
lemma realTwoByTwoRotBlock_one_one (a b : ℝ) : realTwoByTwoRotBlock a b 1 1 = a := rfl

/-- Zero parameters give the $2 \times 2$ zero matrix. -/
@[simp]
lemma realTwoByTwoRotBlock_zero : realTwoByTwoRotBlock 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Parameters `(1, 0)` give the $2 \times 2$ identity matrix. -/
@[simp]
lemma realTwoByTwoRotBlock_one : realTwoByTwoRotBlock 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Addition formula for `Dynamics.realTwoByTwoRotBlock`. -/
lemma realTwoByTwoRotBlock_add (a₁ b₁ a₂ b₂ : ℝ) :
    realTwoByTwoRotBlock (a₁ + a₂) (b₁ + b₂) =
      realTwoByTwoRotBlock a₁ b₁ + realTwoByTwoRotBlock a₂ b₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Subtraction formula for `Dynamics.realTwoByTwoRotBlock`. -/
lemma realTwoByTwoRotBlock_sub (a₁ b₁ a₂ b₂ : ℝ) :
    realTwoByTwoRotBlock (a₁ - a₂) (b₁ - b₂) =
      realTwoByTwoRotBlock a₁ b₁ - realTwoByTwoRotBlock a₂ b₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]

/-- Scalar multiplication formula for `Dynamics.realTwoByTwoRotBlock`. -/
lemma realTwoByTwoRotBlock_smul (c a b : ℝ) :
    c • realTwoByTwoRotBlock a b = realTwoByTwoRotBlock (c * a) (c * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix multiplication of `Dynamics.realTwoByTwoRotBlock` mirrors complex multiplication. -/
lemma realTwoByTwoRotBlock_mul (a₁ b₁ a₂ b₂ : ℝ) :
    realTwoByTwoRotBlock a₁ b₁ * realTwoByTwoRotBlock a₂ b₂ =
      realTwoByTwoRotBlock (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg,
    add_comm]

/-- Powers of `Dynamics.realTwoByTwoRotBlock` follow complex exponentiation $(a + b i)^n$. -/
theorem realTwoByTwoRotBlock_pow (a b : ℝ) (n : ℕ) :
    (realTwoByTwoRotBlock a b) ^ n =
      realTwoByTwoRotBlock (((⟨a, b⟩ : ℂ) ^ n).re) (((⟨a, b⟩ : ℂ) ^ n).im) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, realTwoByTwoRotBlock_mul, pow_succ]
    congr 1 <;> simp

/-- First coordinate of `Matrix.mulVec` for `Dynamics.realTwoByTwoRotBlock`. -/
@[simp]
lemma realTwoByTwoRotBlock_mulVec_zero (a b : ℝ) (v : Fin 2 → ℝ) :
    Matrix.mulVec (realTwoByTwoRotBlock a b) v 0 = a * v 0 + b * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of `Matrix.mulVec` for `Dynamics.realTwoByTwoRotBlock`. -/
@[simp]
lemma realTwoByTwoRotBlock_mulVec_one (a b : ℝ) (v : Fin 2 → ℝ) :
    Matrix.mulVec (realTwoByTwoRotBlock a b) v 1 = -(b * v 0) + a * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end RealTwoByTwoRotBlock

section Witnesses

private noncomputable def dyadicCircleSeq : ℓ^∞(ℕ, ℂ) :=
  ⟨fun k ↦ (Circle.exp (Real.pi / (2 : ℝ) ^ k) : ℂ),
    memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      exact (Circle.norm_coe (Circle.exp (Real.pi / (2 : ℝ) ^ k))).le⟩⟩

private lemma norm_dyadicCircleSeq_apply (k : ℕ) : ‖dyadicCircleSeq k‖ = 1 :=
  Circle.norm_coe (Circle.exp (Real.pi / (2 : ℝ) ^ k))

private lemma exists_two_pow_mul_odd : ∀ m : ℕ, 1 ≤ m → ∃ k q : ℕ, Odd q ∧ m = 2 ^ k * q := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | hodd
    · have hr_pos : 1 ≤ r := by omega
      have hr_lt : r < m := by omega
      obtain ⟨k, q, hq, hr_eq⟩ := ih r hr_lt hr_pos
      refine ⟨k + 1, q, hq, ?_⟩
      rw [hr, ← two_mul, hr_eq, pow_succ', mul_assoc]
    · exact ⟨0, m, hodd, (one_mul m).symm⟩

private lemma not_isUniformlyRigidCLM_dyadicCircleSeq :
    ¬ IsUniformlyRigidCLM (lp.diagonalCLM (p := 2) dyadicCircleSeq) := by
  rw [lp.isUniformlyRigidCLM_diagonalCLM_iff]
  rintro ⟨n, _, hpos, hbound⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hbound 1 zero_lt_one)
  obtain ⟨k, q, hq_odd, hnk_eq⟩ := exists_two_pow_mul_odd (n N) (hpos N)
  have hpow : dyadicCircleSeq k ^ n N = (-1 : ℂ) := by
    have hbase : dyadicCircleSeq k ^ (2 ^ k) = (-1 : ℂ) := by
      have hexp : (Circle.exp (Real.pi / (2 : ℝ) ^ k)) ^ (2 ^ k) = Circle.exp Real.pi := by
        rw [← Circle.exp_natCast_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_div_cancel₀ _ (pow_ne_zero k two_ne_zero)]
      have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hexp
      change (dyadicCircleSeq k) ^ (2 ^ k) = Complex.exp ((Real.pi : ℂ) * Complex.I) at hcoe
      simpa only [Complex.exp_pi_mul_I] using hcoe
    rw [hnk_eq, pow_mul, hbase, Odd.neg_one_pow hq_odd]
  have hle := hN N le_rfl k
  rw [hpow] at hle
  norm_num at hle

/-- Nontrivial infinite-dimensional Hilbert-space witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the dyadic
root-of-unity diagonal multiplier $U$ ($u_k = e^{i \pi / 2^k}$) is rigid (hence recurrent) yet not
uniformly rigid, while $D = 2 U$ is neither recurrent nor rigid, has eigenvalue $-2$, and has
Hilbert adjoint `lp.diagonalCLM (star d)`. -/
theorem exists_nontrivial_lp_diagonal_rigidity_witness :
    ∃ (u d : ℓ^∞(ℕ, ℂ)),
      Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      IsRigidCLM (lp.diagonalCLM (p := 2) u) ∧
      IsRecurrentCLM (lp.diagonalCLM (p := 2) u) ∧
      ¬ IsUniformlyRigidCLM (lp.diagonalCLM (p := 2) u) ∧
      ¬ IsRecurrentCLM (lp.diagonalCLM (p := 2) d) ∧
      ¬ IsRigidCLM (lp.diagonalCLM (p := 2) d) ∧
      Module.End.HasEigenvalue (lp.diagonalCLM (p := 2) d).toLinearMap (-2 : ℂ) ∧
      (lp.diagonalCLM (p := 2) d).adjoint = lp.diagonalCLM (p := 2) (star d) := by
  let u : ℓ^∞(ℕ, ℂ) := dyadicCircleSeq
  let d : ℓ^∞(ℕ, ℂ) := (2 : ℂ) • u
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := by
    refine ⟨lp.single 2 0 (1 : ℂ), 0, fun h0 ↦ ?_⟩
    have h1 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0
    simp at h1
  have hu_rig : IsRigidCLM (lp.diagonalCLM (p := 2) u) :=
    lp.isRigidCLM_diagonalCLM_of_norm_eq_one ENNReal.ofNat_ne_top norm_dyadicCircleSeq_apply
  have hd_norm : ∀ k : ℕ, ‖d k‖ = 2 := fun k ↦ by
    simp [d, u, norm_dyadicCircleSeq_apply]
  have hd_not_rec : ¬ IsRecurrentCLM (lp.diagonalCLM (p := 2) d) := fun hrec ↦ by
    have h21 := (lp.isRecurrentCLM_diagonalCLM_iff_norm_eq_one (p := (2 : ℝ≥0∞))
      ENNReal.ofNat_ne_top two_pos hd_norm).mp hrec
    norm_num at h21
  have hd_eig : Module.End.HasEigenvalue (lp.diagonalCLM (p := 2) d).toLinearMap (-2 : ℂ) := by
    rw [lp.hasEigenvalue_diagonalCLM_iff]
    refine ⟨0, ?_⟩
    change (2 : ℂ) * (Circle.exp (Real.pi / (2 : ℝ) ^ (0 : ℕ)) : ℂ) = -2
    simp [Complex.exp_pi_mul_I]
  exact ⟨u, d, hnt, hu_rig, hu_rig.isRecurrentCLM, not_isUniformlyRigidCLM_dyadicCircleSeq,
    hd_not_rec, fun hrig ↦ hd_not_rec hrig.isRecurrentCLM, hd_eig, lp.adjoint_diagonalCLM d⟩

/-- Nontrivial $2$-dimensional Euclidean witness: the $\pi/2$-rotation operator on
`EuclideanSpace ℝ (Fin 2)` induced by `Dynamics.realTwoByTwoRotBlock 0 1` is nonzero, distinct from
the identity, and uniformly rigid (hence rigid and recurrent) via $B(0, 1)^4 = I_2$. -/
theorem exists_nontrivial_realTwoByTwoRotBlock_rigid_witness :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      T ≠ 0 ∧ T ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsUniformlyRigidCLM T ∧ IsRigidCLM T ∧ IsRecurrentCLM T := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := realTwoByTwoRotBlock 0 1
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    J.toEuclideanLin.toContinuousLinearMap
  have hpow : ∀ n : ℕ, T ^ n = (J ^ n).toEuclideanLin.toContinuousLinearMap := fun n ↦ by
    induction n with
    | zero => ext x i; simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext x i
      simp [T, mul_apply_eq_comp]
  have hJ4 : J ^ 4 = 1 := by
    dsimp only [J]
    rw [realTwoByTwoRotBlock_pow]
    have hi4 : (⟨0, 1⟩ : ℂ) ^ 4 = 1 := by
      have hi : (⟨0, 1⟩ : ℂ) = Complex.I := rfl
      rw [hi, Complex.I_pow_four]
    rw [hi4, Complex.one_re, Complex.one_im, realTwoByTwoRotBlock_one]
  have hT4k : ∀ k : ℕ, T ^ (4 * k) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ by
      rw [hpow (4 * k), pow_mul, hJ4, one_pow]
      ext x i
      simp
  have hur : IsUniformlyRigidCLM T := by
    rw [isUniformlyRigidCLM_iff]
    refine ⟨fun k ↦ 4 * k, fun _ _ (h : _ < _) ↦ by dsimp only; omega, ?_⟩
    exact tendsto_const_nhds.congr fun k ↦ by simp only [hT4k k, sub_self, norm_zero]
  let e₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun idx : Fin 2 ↦ if idx = 0 then (1 : ℝ) else 0)
  have hne0 : T ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) (DFunLike.congr_fun h0 e₀)
    change Matrix.mulVec J e₀.ofLp 1 = 0 at h
    simp [J, e₀] at h
  have hne1 : T ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun hid ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (DFunLike.congr_fun hid e₀)
    change Matrix.mulVec J e₀.ofLp 0 = 1 at h
    simp [J, e₀] at h
  exact ⟨T, inferInstance, hne0, hne1, hur, hur.isRigidCLM, hur.isRigidCLM.isRecurrentCLM⟩

end Witnesses

end Dynamics
