module

public import PaperLib.NumberTheory.DiophantineApproximation.DisplacementVectors.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Dirichlet Spectra, Cylinder Criterion, and Badly Approximable Vectors

Dirichlet spectrum theory, bad approximability for seminorms on $\mathbb{R}^d$, cylinder
characterizations of best approximations, and concrete domain witnesses:

- **Displacement congruence and $\limsup$ bridge**: eventual agreement of short/long
  displacements (`TauCeti.IsBestApproxSeq.eventually_shortDisplacement_eq`,
  `TauCeti.IsBestApproxSeq.eventually_longDisplacement_eq`), norm congruence
  (`TauCeti.IsBestApproxSeq.limsup_norm_longDisplacement_congr`), and
  `TauCeti.IsBestApproxSeq.limsup_rpow_mul_minLatticeDist_eq_norm_longDisplacement`.
- **Badly approximable vectors**: `TauCeti.IsBadlyApproximableVec`, irrationality and dimension
  positivity, `sInf` and short-displacement characterizations, and one-dimensional equivalence
  (`TauCeti.isBadlyApproximableVec_finOne_normSeminorm_iff`).
- **Dirichlet spectra and convergence**: `TauCeti.IsDirichletConverging`,
  `TauCeti.dirichletSpectrum`, `TauCeti.badlyApproximableDirichletSpectrum`,
  `TauCeti.limDirichletSpectrum`, definite-seminorm `minLatticeDist` descriptions, and inclusions.
- **Approximation cylinders and growth criterion**: `TauCeti.approxCylinder`,
  `TauCeti.bestApproxCylinder`, interior characterizations,
  `TauCeti.isBestApproxSeq_of_disjoint_interior_bestApproxCylinder`, and
  `TauCeti.not_isBadlyApproximableVec_of_unbounded_den_ratio`.
- **Concrete `[Nontrivial]` witnesses**: `TauCeti.zero_mem_limDirichletSpectrum_finTwo`,
  `TauCeti.not_isBadlyApproximableVec_finTwo_zero_sqrtTwo`,
  `TauCeti.two_not_mem_dirichletSpectrum_finTwo`,
  and `TauCeti.isBadlyApproximableVec_finOne_sqrtTwo`.

## Main declarations

- `TauCeti.IsBestApproxSeq.eventually_shortDisplacement_eq`,
  `TauCeti.IsBestApproxSeq.eventually_longDisplacement_eq`,
  `TauCeti.IsBestApproxSeq.limsup_norm_longDisplacement_congr`,
  `TauCeti.IsBestApproxSeq.limsup_rpow_mul_minLatticeDist_eq_norm_longDisplacement`
- `TauCeti.IsBadlyApproximableVec`, `TauCeti.isBadlyApproximableVec_iff_sInf_pos`,
  `TauCeti.IsBestApproxSeq.isBadlyApproximableVec_iff_exists_pos_le_norm_shortDisplacement`,
  `TauCeti.IsBestApproxSeq.isBadlyApproximableVec_iff_sInf_norm_shortDisplacement_pos`,
  `TauCeti.isBadlyApproximableVec_finOne_normSeminorm_iff`
- `TauCeti.IsDirichletConverging`, `TauCeti.dirichletSpectrum`,
  `TauCeti.badlyApproximableDirichletSpectrum`, `TauCeti.limDirichletSpectrum`,
  `TauCeti.dirichletSpectrum_eq_limsup_rpow_mul_minLatticeDist`,
  `TauCeti.badlyApproximableDirichletSpectrum_subset_dirichletSpectrum`,
  `TauCeti.limDirichletSpectrum_subset_dirichletSpectrum`,
  `TauCeti.dirichletSpectrum_subset_Icc_asympDirichletConst`,
  `TauCeti.dirichletSpectrum_subset_Icc`
- `TauCeti.approxCylinder`, `TauCeti.bestApproxCylinder`,
  `TauCeti.strictApproxCylinder_subset_interior_approxCylinder`,
  `TauCeti.interior_approxCylinder_eq`,
  `TauCeti.isBestApproxSeq_of_disjoint_interior_bestApproxCylinder`,
  `TauCeti.not_isBadlyApproximableVec_of_unbounded_den_ratio`
- `TauCeti.tendsto_norm_longDisplacement_finTwo_zero_sqrtTwo`,
  `TauCeti.zero_mem_limDirichletSpectrum_finTwo`,
  `TauCeti.not_isBadlyApproximableVec_finTwo_zero_sqrtTwo`,
  `TauCeti.two_not_mem_dirichletSpectrum_finTwo`,
  `TauCeti.isBadlyApproximableVec_finOne_sqrtTwo`

## References

* Alon Agin, *Constructing Displacement Vectors*, arXiv:2308.03049 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace TauCeti

private lemma neZero_dim_of_not_mem_ratVecSet {d : ℕ} {v : Fin d → ℝ} (hv : v ∉ ratVecSet d) :
    NeZero d :=
  ⟨fun h ↦ hv (by subst h; simp [ratVecSet_zero])⟩

/-! ### Section 1: Displacement Congruence and Limsup Bridge -/

section BestApproxCongr

/-- Lower coboundedness guard along `atTop` for `n ↦ N (α_n(v))`. -/
theorem isCoboundedUnder_norm_shortDisplacement {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ N (shortDisplacement d v q p n)) :=
  IsCoboundedUnder.of_frequently_ge
    (Eventually.frequently (Eventually.of_forall fun _ ↦ apply_nonneg N _))

namespace IsBestApproxSeq

variable {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ}
variable {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}

/-- For a definite seminorm `N`, any two best approximation sequences for `v` produce identical
short displacement vectors `shortDisplacement` eventually. -/
theorem eventually_shortDisplacement_eq (hN : N.IsDefinite) {q₁ q₂ : ℕ → ℕ}
    {p₁ p₂ : ℕ → Fin d → ℤ} (h₁ : IsBestApproxSeq N v q₁ p₁) (h₂ : IsBestApproxSeq N v q₂ p₂) :
    ∀ᶠ n : ℕ in atTop,
      shortDisplacement d v q₁ p₁ n = shortDisplacement d v q₂ p₂ n := by
  refine (h₁.eventually_num_eq hN h₂).mono fun n hn ↦ ?_
  simp only [shortDisplacement_def, h₁.den_eq h₂ n, hn]

/-- For a definite seminorm `N`, any two best approximation sequences for `v` produce identical
long displacement vectors `longDisplacement` eventually. -/
theorem eventually_longDisplacement_eq (hN : N.IsDefinite) {q₁ q₂ : ℕ → ℕ}
    {p₁ p₂ : ℕ → Fin d → ℤ} (h₁ : IsBestApproxSeq N v q₁ p₁) (h₂ : IsBestApproxSeq N v q₂ p₂) :
    ∀ᶠ n : ℕ in atTop,
      longDisplacement d v q₁ p₁ n = longDisplacement d v q₂ p₂ n := by
  refine (h₁.eventually_num_eq hN h₂).mono fun n hn ↦ ?_
  simp only [longDisplacement_def, h₁.den_eq h₂ n, h₁.den_eq h₂ (n + 1), hn]

/-- Any two best approximation sequences for `v` have equal short displacement norms at every
index `n : ℕ`. -/
theorem norm_shortDisplacement_congr {q₁ q₂ : ℕ → ℕ} {p₁ p₂ : ℕ → Fin d → ℤ}
    (h₁ : IsBestApproxSeq N v q₁ p₁) (h₂ : IsBestApproxSeq N v q₂ p₂) (n : ℕ) :
    N (shortDisplacement d v q₁ p₁ n) = N (shortDisplacement d v q₂ p₂ n) := by
  rw [h₁.norm_shortDisplacement_eq, h₂.norm_shortDisplacement_eq, h₁.den_eq h₂ n]

/-- Any two best approximation sequences for `v` have equal long displacement norms at every
index `n : ℕ`. -/
theorem norm_longDisplacement_congr {q₁ q₂ : ℕ → ℕ} {p₁ p₂ : ℕ → Fin d → ℤ}
    (h₁ : IsBestApproxSeq N v q₁ p₁) (h₂ : IsBestApproxSeq N v q₂ p₂) (n : ℕ) :
    N (longDisplacement d v q₁ p₁ n) = N (longDisplacement d v q₂ p₂ n) := by
  rw [h₁.norm_longDisplacement_eq, h₂.norm_longDisplacement_eq, h₁.den_eq h₂ n,
    h₁.den_eq h₂ (n + 1)]

/-- Any two best approximation sequences for `v` yield the same `limsup` of long displacement
norms. -/
theorem limsup_norm_longDisplacement_congr {q₁ q₂ : ℕ → ℕ} {p₁ p₂ : ℕ → Fin d → ℤ}
    (h₁ : IsBestApproxSeq N v q₁ p₁) (h₂ : IsBestApproxSeq N v q₂ p₂) :
    limsup (fun n : ℕ ↦ N (longDisplacement d v q₁ p₁ n)) atTop =
      limsup (fun n : ℕ ↦ N (longDisplacement d v q₂ p₂ n)) atTop :=
  limsup_congr (Eventually.of_forall fun n ↦ h₁.norm_longDisplacement_congr h₂ n)

/-- Every `T ≥ 1` lies in a unique denominator interval `[q n, q (n + 1))`. -/
theorem exists_nat_den_le_lt (h : IsBestApproxSeq N v q p) {T : ℝ} (hT : 1 ≤ T) :
    ∃ n : ℕ, (q n : ℝ) ≤ T ∧ T < (q (n + 1) : ℝ) := by
  classical
  let S : Finset ℕ := (Finset.range (⌊T⌋₊ + 2)).filter (fun n ↦ (q n : ℝ) ≤ T)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa [h.den_zero] using hT⟩
  let n : ℕ := S.max' ⟨0, h0S⟩
  refine ⟨n, (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2, ?_⟩
  by_contra hle; push Not at hle
  have hge : n + 2 ≤ q (n + 1) := h.den_ge_succ (n + 1)
  have hqfloor : q (n + 1) ≤ ⌊T⌋₊ := (Nat.le_floor_iff (zero_le_one.trans hT)).mpr hle
  have hmem : n + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  exact (Nat.lt_succ_self n).not_ge (Finset.le_max' S (n + 1) hmem)

/-- Upper boundedness guard along `atTop` for `n ↦ N (α_n(v))`. -/
theorem isBoundedUnder_norm_shortDisplacement (h : IsBestApproxSeq N v q p) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ N (shortDisplacement d v q p n)) :=
  isBoundedUnder_of ⟨uniformDirichletConst N, fun n ↦
    (h.norm_shortDisplacement_lt_longDisplacement n).le.trans
      (h.norm_longDisplacement_le_uniformDirichletConst n)⟩

/-- Equivalence of continuous and discrete Dirichlet `limsup`s along any best approximation
sequence:
$\limsup_{T \to \infty} T^{1/d} \min_{1 \le q \le T} \langle q v \rangle_N =
\limsup_{n \to \infty} N(\beta_n(v))$. -/
theorem limsup_rpow_mul_minLatticeDist_eq_norm_longDisplacement (h : IsBestApproxSeq N v q p) :
    limsup (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) atTop =
      limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop := by
  have hne : NeZero d := h.neZero_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h1d_nn : (0 : ℝ) ≤ 1 / (d : ℝ) := one_div_nonneg.mpr hd_pos.le
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| eventually_lt_of_limsup_lt
      (lt_add_of_pos_right _ hε) h.isBoundedUnder_norm_longDisplacement
    refine limsup_le_of_le (isCoboundedUnder_rpow_mul_minLatticeDist N v)
      ((eventually_ge_atTop (q N₀ : ℝ)).mono fun T hT ↦ ?_)
    have h1q0 : (1 : ℝ) ≤ q N₀ := by exact_mod_cast h.one_le_den N₀
    obtain ⟨n, hqn_le, hT_lt⟩ := h.exists_nat_den_le_lt (h1q0.trans hT)
    have hNn : N₀ ≤ n := by
      by_contra hlt
      have hqle : (q (n + 1) : ℝ) ≤ q N₀ := by
        exact_mod_cast h.strictMono_den.monotone (by omega : n + 1 ≤ N₀)
      linarith
    have hrpow : T ^ (1 / (d : ℝ)) ≤ (q (n + 1) : ℝ) ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (zero_le_one.trans (h1q0.trans hT)) hT_lt.le h1d_nn
    calc T ^ (1 / (d : ℝ)) * minLatticeDist N v T
          = T ^ (1 / (d : ℝ)) * latticeDist N ((q n : ℝ) • v) := by
              rw [h.minLatticeDist_eq hqn_le hT_lt]
      _ ≤ (q (n + 1) : ℝ) ^ (1 / (d : ℝ)) * latticeDist N ((q n : ℝ) • v) :=
          mul_le_mul_of_nonneg_right hrpow (latticeDist_nonneg N _)
      _ = N (longDisplacement d v q p n) := (h.norm_longDisplacement_eq n).symm
      _ ≤ limsup (fun k : ℕ ↦ N (longDisplacement d v q p k)) atTop + ε := (hN₀ n hNn).le
  · obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp <| eventually_lt_of_limsup_lt
      (lt_add_of_pos_right _ hε) (isBoundedUnder_rpow_mul_minLatticeDist N v)
    refine limsup_le_of_le (isCoboundedUnder_norm_longDisplacement N v q p) ?_
    have hq_ev : ∀ᶠ n : ℕ in atTop, T₀ < (q (n + 1) : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp
        (h.tendsto_den_atTop.comp (tendsto_add_atTop_nat 1))).eventually (eventually_gt_atTop T₀)
    refine hq_ev.mono fun n hnT₀ ↦ ?_
    let Tk : ℕ → ℝ := fun k ↦ (q (n + 1) : ℝ) - 1 / ((k : ℝ) + 2)
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto Tk atTop (𝓝 (q (n + 1) : ℝ)) := by
      simpa [Tk] using (tendsto_const_nhds (x := (q (n + 1) : ℝ))).sub h0
    have hqn_succ : (q n : ℝ) + 1 ≤ (q (n + 1) : ℝ) := by exact_mod_cast h.den_lt_succ n
    have hbound : ∀ᶠ k : ℕ in atTop,
        Tk k ^ (1 / (d : ℝ)) * latticeDist N ((q n : ℝ) • v) ≤
          limsup (fun S : ℝ ↦ S ^ (1 / (d : ℝ)) * minLatticeDist N v S) atTop + ε := by
      refine (htend.eventually (Ioi_mem_nhds hnT₀)).mono fun k hkT₀ ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_lt1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).mpr (by linarith)
      have hlo : (q n : ℝ) ≤ Tk k := by dsimp [Tk]; linarith
      have hhi : Tk k < (q (n + 1) : ℝ) := by dsimp [Tk]; linarith [one_div_pos.mpr hk_pos]
      rw [← h.minLatticeDist_eq hlo hhi]
      exact (hT₀ (Tk k) hkT₀.le).le
    rw [h.norm_longDisplacement_eq n]
    exact le_of_tendsto
      ((_root_.Filter.Tendsto.rpow_const htend (Or.inr h1d_nn)).mul_const _) hbound

end IsBestApproxSeq

end BestApproxCongr

/-! ### Section 2: Badly Approximable Vectors -/

section BadlyApproximableVec

/-- A vector `v : Fin d → ℝ` is **badly approximable** with respect to `N` if
$\inf_{T \ge 1} T^{1/d} \min_{1 \le q \le T} \langle q v \rangle_N > 0$, i.e., there exists
`c > 0` such that `c ≤ T ^ (1 / (d : ℝ)) * minLatticeDist N v T` for all `T ≥ 1`. -/
def IsBadlyApproximableVec {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 1 ≤ T → c ≤ T ^ (1 / (d : ℝ)) * minLatticeDist N v T

/-- Definitional unfolding of `TauCeti.IsBadlyApproximableVec`. -/
theorem isBadlyApproximableVec_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    IsBadlyApproximableVec N v =
      (∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 1 ≤ T →
        c ≤ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) := rfl

/-- Characterization of `TauCeti.IsBadlyApproximableVec`. -/
@[simp, grind =]
theorem isBadlyApproximableVec_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    IsBadlyApproximableVec N v ↔
      ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 1 ≤ T →
        c ≤ T ^ (1 / (d : ℝ)) * minLatticeDist N v T := Iff.rfl

/-- Every badly approximable vector is irrational (`v ∉ ratVecSet d`). -/
theorem IsBadlyApproximableVec.not_mem_ratVecSet {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {v : Fin d → ℝ} (h : IsBadlyApproximableVec N v) : v ∉ ratVecSet d := by
  intro hv
  obtain ⟨c, hc, hbd⟩ := h
  obtain ⟨q, hq1, p, hqp⟩ := mem_ratVecSet_iff_exists_nat_smul.mp hv
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hmin0 : minLatticeDist N v (q : ℝ) = 0 := by
    refine le_antisymm ?_ (minLatticeDist_nonneg N v _)
    calc minLatticeDist N v (q : ℝ) ≤ latticeDist N ((q : ℝ) • v) :=
          minLatticeDist_le N v hq1 le_rfl
      _ = latticeDist N (fun i ↦ (p i : ℝ)) := by rw [hqp]
      _ = 0 := latticeDist_intCast N p
  have hcle := hbd (q : ℝ) h1q
  rw [hmin0, mul_zero] at hcle
  linarith

/-- Any space admitting a badly approximable vector has positive dimension (`NeZero d`). -/
theorem IsBadlyApproximableVec.neZero_dim {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ}
    (h : IsBadlyApproximableVec N v) : NeZero d :=
  neZero_dim_of_not_mem_ratVecSet h.not_mem_ratVecSet

/-- Lower boundedness guard for `{T ^ (1 / d) * minLatticeDist N v T | T ≥ 1}`. -/
theorem bddBelow_rpow_mul_minLatticeDist_set {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (v : Fin d → ℝ) :
    BddBelow {r : ℝ | ∃ T : ℝ, 1 ≤ T ∧ r = T ^ (1 / (d : ℝ)) * minLatticeDist N v T} :=
  ⟨0, fun _ ⟨T, hT, hTr⟩ ↦ hTr ▸ mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hT) _)
    (minLatticeDist_nonneg N v T)⟩

/-- Nonemptiness guard for `{T ^ (1 / d) * minLatticeDist N v T | T ≥ 1}`. -/
theorem nonempty_rpow_mul_minLatticeDist_set {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (v : Fin d → ℝ) :
    {r : ℝ | ∃ T : ℝ, 1 ≤ T ∧ r = T ^ (1 / (d : ℝ)) * minLatticeDist N v T}.Nonempty :=
  ⟨(1 : ℝ) ^ (1 / (d : ℝ)) * minLatticeDist N v 1, 1, le_rfl, rfl⟩

/-- `TauCeti.IsBadlyApproximableVec N v` holds iff
$\inf_{T \ge 1} T^{1/d} \min_{1 \le q \le T} \langle q v \rangle_N > 0$. -/
theorem isBadlyApproximableVec_iff_sInf_pos {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (v : Fin d → ℝ) :
    IsBadlyApproximableVec N v ↔
      0 < sInf {r : ℝ | ∃ T : ℝ, 1 ≤ T ∧
        r = T ^ (1 / (d : ℝ)) * minLatticeDist N v T} :=
  ⟨fun ⟨_, hc, hbd⟩ ↦ hc.trans_le (le_csInf (nonempty_rpow_mul_minLatticeDist_set N v)
      fun _ ⟨T, hT, hTr⟩ ↦ hTr ▸ hbd T hT),
    fun hpos ↦ ⟨_, hpos, fun T hT ↦ csInf_le (bddBelow_rpow_mul_minLatticeDist_set N v)
      ⟨T, hT, rfl⟩⟩⟩

/-- Scaling the seminorm by `c > 0` (`c : ℝ≥0`) preserves `TauCeti.IsBadlyApproximableVec`. -/
theorem isBadlyApproximableVec_nnreal_smul_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {c : ℝ≥0}
    (hc : 0 < c) (v : Fin d → ℝ) :
    IsBadlyApproximableVec (c • N) v ↔ IsBadlyApproximableVec N v := by
  have hcR : (0 : ℝ) < c := hc
  simp only [isBadlyApproximableVec_iff, minLatticeDist_nnreal_smul]
  constructor
  · rintro ⟨a, ha, hbd⟩
    refine ⟨a / c, div_pos ha hcR, fun T hT ↦ (div_le_iff₀ hcR).mpr ?_⟩
    linarith [hbd T hT, show T ^ (1 / (d : ℝ)) * ((c : ℝ) * minLatticeDist N v T) =
      T ^ (1 / (d : ℝ)) * minLatticeDist N v T * c by ring]
  · rintro ⟨a, ha, hbd⟩
    refine ⟨c * a, mul_pos hcR ha, fun T hT ↦ ?_⟩
    calc (c : ℝ) * a ≤ (c : ℝ) * (T ^ (1 / (d : ℝ)) * minLatticeDist N v T) :=
          mul_le_mul_of_nonneg_left (hbd T hT) hcR.le
      _ = T ^ (1 / (d : ℝ)) * ((c : ℝ) * minLatticeDist N v T) := by ring

/-- Scaling the seminorm by `c > 0` (`c : ℝ`) preserves `TauCeti.IsBadlyApproximableVec`. -/
theorem isBadlyApproximableVec_smul_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {c : ℝ}
    (hc : 0 < c) (v : Fin d → ℝ) :
    IsBadlyApproximableVec (c.toNNReal • N) v ↔ IsBadlyApproximableVec N v :=
  isBadlyApproximableVec_nnreal_smul_iff N (Real.toNNReal_pos.mpr hc) v

namespace IsBestApproxSeq

variable {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ}
variable {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}

/-- Along any best approximation sequence, `v` is badly approximable iff all short displacement
norms `N (α_n(v))` (`n : ℕ`) are uniformly bounded away from `0`. -/
theorem isBadlyApproximableVec_iff_forall_norm_shortDisplacement (h : IsBestApproxSeq N v q p) :
    IsBadlyApproximableVec N v ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ N (shortDisplacement d v q p n) := by
  have hne : NeZero d := h.neZero_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  constructor
  · rintro ⟨c, hc, hbd⟩
    refine ⟨c, hc, fun n ↦ ?_⟩
    have h1q : (1 : ℝ) ≤ q n := by exact_mod_cast h.one_le_den n
    have hlt : (q n : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast h.den_lt_succ n
    have hstep := hbd (q n : ℝ) h1q
    rwa [h.minLatticeDist_eq le_rfl hlt, ← h.norm_shortDisplacement_eq n] at hstep
  · rintro ⟨c, hc, hbd⟩
    refine ⟨c, hc, fun T hT ↦ ?_⟩
    obtain ⟨n, hqn_le, hT_lt⟩ := h.exists_nat_den_le_lt hT
    have hrpow : (q n : ℝ) ^ (1 / (d : ℝ)) ≤ T ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hqn_le (one_div_nonneg.mpr hd_pos.le)
    calc c ≤ N (shortDisplacement d v q p n) := hbd n
      _ = (q n : ℝ) ^ (1 / (d : ℝ)) * latticeDist N ((q n : ℝ) • v) :=
          h.norm_shortDisplacement_eq n
      _ ≤ T ^ (1 / (d : ℝ)) * latticeDist N ((q n : ℝ) • v) :=
          mul_le_mul_of_nonneg_right hrpow (latticeDist_nonneg N _)
      _ = T ^ (1 / (d : ℝ)) * minLatticeDist N v T := by rw [h.minLatticeDist_eq hqn_le hT_lt]

/-- Along any best approximation sequence, `v` is badly approximable iff `N (α_n(v))` for
`n ≥ 1` is uniformly bounded away from `0` (the `n = 0` term `⟨v⟩_N` is always positive). -/
theorem isBadlyApproximableVec_iff_exists_pos_le_norm_shortDisplacement
    (h : IsBestApproxSeq N v q p) :
    IsBadlyApproximableVec N v ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ N (shortDisplacement d v q p n) := by
  rw [h.isBadlyApproximableVec_iff_forall_norm_shortDisplacement]
  refine ⟨fun ⟨c, hc, hbd⟩ ↦ ⟨c, hc, fun n _ ↦ hbd n⟩, fun ⟨c, hc, hbd⟩ ↦ ?_⟩
  have h0_pos : 0 < N (shortDisplacement d v q p 0) := by
    have hpos := h.latticeDist_pos 0
    rw [h.norm_shortDisplacement_eq 0, h.den_zero, Nat.cast_one, Real.one_rpow, one_mul]
    simpa [h.den_zero] using hpos
  refine ⟨min c (N (shortDisplacement d v q p 0)), lt_min hc h0_pos, fun n ↦ ?_⟩
  rcases n with _ | k
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (hbd (k + 1) (Nat.le_add_left 1 k))

/-- Along any best approximation sequence, `v` is badly approximable iff
`0 < sInf ((fun n ↦ N (α_n(v))) '' Set.Ici 1)`. -/
theorem isBadlyApproximableVec_iff_sInf_norm_shortDisplacement_pos
    (h : IsBestApproxSeq N v q p) :
    IsBadlyApproximableVec N v ↔
      0 < sInf ((fun n : ℕ ↦ N (shortDisplacement d v q p n)) '' Set.Ici 1) := by
  rw [h.isBadlyApproximableVec_iff_exists_pos_le_norm_shortDisplacement]
  let S : Set ℝ := (fun n : ℕ ↦ N (shortDisplacement d v q p n)) '' Set.Ici 1
  have hS_ne : S.Nonempty := ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ apply_nonneg N _⟩
  exact ⟨fun ⟨c, hc, hbd⟩ ↦ hc.trans_le (le_csInf hS_ne fun _ ⟨n, hn, hnr⟩ ↦ hnr ▸ hbd n hn),
    fun hpos ↦ ⟨sInf S, hpos, fun n hn ↦ csInf_le hS_bdd ⟨n, hn, rfl⟩⟩⟩

end IsBestApproxSeq

private lemma norm_finOne (u : Fin 1 → ℝ) : ‖u‖ = |u 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
    fin_cases i; exact le_rfl)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0)

/-- In dimension `1` with `normSeminorm ℝ (Fin 1 → ℝ)`, lattice distance is distance to the
nearest integer: `latticeDist (normSeminorm ℝ (Fin 1 → ℝ)) u = |u 0 - round (u 0)|`. -/
theorem latticeDist_finOne_normSeminorm (u : Fin 1 → ℝ) :
    latticeDist (normSeminorm ℝ (Fin 1 → ℝ)) u = |u 0 - round (u 0)| := by
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · refine (latticeDist_le _ u (fun _ ↦ round (u 0))).trans_eq ?_
    change ‖u - fun _ ↦ (round (u 0) : ℝ)‖ = |u 0 - round (u 0)|
    rw [norm_finOne]; simp
  · rintro _ ⟨p, rfl⟩
    change |u 0 - round (u 0)| ≤ ‖u - fun i ↦ (p i : ℝ)‖
    rw [norm_finOne]; simpa [Pi.sub_apply] using round_le (u 0) (p 0)

/-- In dimension `1` with `normSeminorm ℝ (Fin 1 → ℝ)`, `IsBadlyApproximableVec` coincides with
one-dimensional `TauCeti.BadlyApproximable`. -/
theorem isBadlyApproximableVec_finOne_normSeminorm_iff (v : Fin 1 → ℝ) :
    IsBadlyApproximableVec (normSeminorm ℝ (Fin 1 → ℝ)) v ↔ BadlyApproximable (v 0) := by
  rw [isBadlyApproximableVec_iff, badlyApproximable_iff]
  have hrpow (T : ℝ) : T ^ (1 / ((1 : ℕ) : ℝ)) = T := by simp
  have hdist (q : ℕ) :
      latticeDist (normSeminorm ℝ (Fin 1 → ℝ)) ((q : ℝ) • v) =
        |(q : ℝ) * v 0 - round ((q : ℝ) * v 0)| := by
    rw [latticeDist_finOne_normSeminorm]; simp
  constructor
  · rintro ⟨c, hc, hbd⟩
    refine ⟨c, hc, fun q hq ↦ ?_⟩
    have hle := hbd (q : ℝ) (by exact_mod_cast hq)
    rw [hrpow (q : ℝ)] at hle
    calc c ≤ (q : ℝ) * minLatticeDist (normSeminorm ℝ (Fin 1 → ℝ)) v (q : ℝ) := hle
      _ ≤ (q : ℝ) * latticeDist (normSeminorm ℝ (Fin 1 → ℝ)) ((q : ℝ) • v) :=
          mul_le_mul_of_nonneg_left (minLatticeDist_le _ v hq le_rfl) (Nat.cast_nonneg q)
      _ = (q : ℝ) * |(q : ℝ) * v 0 - round ((q : ℝ) * v 0)| := by rw [hdist q]
  · rintro ⟨c, hc, hbd⟩
    refine ⟨c, hc, fun T hT ↦ ?_⟩
    obtain ⟨q, hq1, hqT, hmin⟩ :=
      exists_nat_minLatticeDist_eq (normSeminorm ℝ (Fin 1 → ℝ)) v hT
    rw [hrpow T, hmin, hdist q]
    exact (hbd q hq1).trans (mul_le_mul_of_nonneg_right hqT (abs_nonneg _))

end BadlyApproximableVec

/-! ### Section 3: Dirichlet Spectra and Convergence -/

section DirichletSpectra

/-- A vector `v : Fin d → ℝ` is **Dirichlet converging** with respect to `N` if it admits a
best approximation sequence `(q, p)` whose long displacement norms `N (β_n(v))` converge as
`n → ∞`. -/
def IsDirichletConverging {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) : Prop :=
  ∃ (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (L : ℝ),
    IsBestApproxSeq N v q p ∧
    Tendsto (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop (𝓝 L)

/-- Definitional unfolding of `TauCeti.IsDirichletConverging`. -/
theorem isDirichletConverging_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    IsDirichletConverging N v =
      (∃ (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (L : ℝ),
        IsBestApproxSeq N v q p ∧
        Tendsto (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop (𝓝 L)) := rfl

/-- Characterization of `TauCeti.IsDirichletConverging`. -/
@[simp, grind =]
theorem isDirichletConverging_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    IsDirichletConverging N v ↔
      ∃ (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (L : ℝ),
        IsBestApproxSeq N v q p ∧
        Tendsto (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop (𝓝 L) := Iff.rfl

/-- Any Dirichlet converging vector is irrational (`v ∉ ratVecSet d`). -/
theorem IsDirichletConverging.not_mem_ratVecSet {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {v : Fin d → ℝ} (h : IsDirichletConverging N v) : v ∉ ratVecSet d := by
  obtain ⟨_, _, _, hqp, _⟩ := h; exact hqp.not_mem_ratVecSet

/-- Any space admitting a Dirichlet converging vector has positive dimension (`NeZero d`). -/
theorem IsDirichletConverging.neZero_dim {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ}
    (h : IsDirichletConverging N v) : NeZero d :=
  neZero_dim_of_not_mem_ratVecSet h.not_mem_ratVecSet

/-- `TauCeti.IsDirichletConverging N v` holds iff the long displacement norms converge along a
given best approximation sequence `(q, p)`. -/
theorem IsBestApproxSeq.isDirichletConverging_iff {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ} (h : IsBestApproxSeq N v q p) :
    IsDirichletConverging N v ↔
      ∃ L : ℝ, Tendsto (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop (𝓝 L) :=
  ⟨fun ⟨_, _, L, h', hL⟩ ↦ ⟨L, hL.congr fun n ↦ h'.norm_longDisplacement_congr h n⟩,
    fun ⟨L, hL⟩ ↦ ⟨q, p, L, h, hL⟩⟩

/-- For a definite seminorm `N` and irrational `v ∉ ratVecSet d`, `TauCeti.IsDirichletConverging`
holds iff the long displacement norms converge along every best approximation sequence for `v`. -/
theorem isDirichletConverging_iff_forall_isBestApproxSeq {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) {v : Fin d → ℝ} (hv : v ∉ ratVecSet d) :
    IsDirichletConverging N v ↔
      ∀ (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ), IsBestApproxSeq N v q p →
        ∃ L : ℝ, Tendsto (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop (𝓝 L) :=
  ⟨fun hconv _ _ hqp ↦ hqp.isDirichletConverging_iff.mp hconv, fun hall ↦
    let ⟨q, p, hqp⟩ := exists_isBestApproxSeq hN hv
    hqp.isDirichletConverging_iff.mpr (hall q p hqp)⟩

/-- The **Dirichlet spectrum**
$\mathbb{D}_{d,N} := \{ \limsup_{n \to \infty} N(\beta_n(v)) \mid
v \in \mathbb{R}^d \setminus \mathbb{Q}^d \}$. -/
def dirichletSpectrum (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) : Set ℝ :=
  {x : ℝ | ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
    IsBestApproxSeq N v q p ∧
    x = limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop}

/-- Definitional unfolding of `TauCeti.dirichletSpectrum`. -/
theorem dirichletSpectrum_def (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) :
    dirichletSpectrum d N =
      {x : ℝ | ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
        IsBestApproxSeq N v q p ∧
        x = limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop} := rfl

/-- Membership characterization of `TauCeti.dirichletSpectrum`. -/
@[simp, grind =]
theorem mem_dirichletSpectrum_iff (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) (x : ℝ) :
    x ∈ dirichletSpectrum d N ↔
      ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
        IsBestApproxSeq N v q p ∧
        x = limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop := Iff.rfl

/-- In dimension zero, the Dirichlet spectrum is empty. -/
theorem dirichletSpectrum_zero (N : Seminorm ℝ (Fin 0 → ℝ)) : dirichletSpectrum 0 N = ∅ := by
  ext x; simp only [mem_dirichletSpectrum_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨v, q, p, h, _⟩; exact h.not_mem_ratVecSet (by simp [ratVecSet_zero])

/-- The `limsup` of long displacement norms along any best approximation sequence lies in
`TauCeti.dirichletSpectrum`. -/
theorem IsBestApproxSeq.limsup_norm_longDisplacement_mem_dirichletSpectrum {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (h : IsBestApproxSeq N v q p) :
    limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop ∈ dirichletSpectrum d N :=
  ⟨v, q, p, h, rfl⟩

/-- For a definite seminorm `N`, `TauCeti.dirichletSpectrum d N` coincides with the set of
continuous-parameter $\limsup_{T \to \infty} T^{1/d} \min_{1 \le q \le T} \langle q v \rangle_N$
over irrational vectors $v \in \mathbb{R}^d \setminus \mathbb{Q}^d$. -/
theorem dirichletSpectrum_eq_limsup_rpow_mul_minLatticeDist {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite) :
    dirichletSpectrum d N =
      {x : ℝ | ∃ v : Fin d → ℝ, v ∉ ratVecSet d ∧
        x = limsup (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) atTop} := by
  ext x
  refine ⟨fun ⟨v, _, _, hqp, hxr⟩ ↦
      ⟨v, hqp.not_mem_ratVecSet,
        hxr ▸ hqp.limsup_rpow_mul_minLatticeDist_eq_norm_longDisplacement.symm⟩,
    fun ⟨v, hv, hxr⟩ ↦ ?_⟩
  obtain ⟨q, p, hqp⟩ := exists_isBestApproxSeq hN hv
  exact ⟨v, q, p, hqp, hxr ▸ hqp.limsup_rpow_mul_minLatticeDist_eq_norm_longDisplacement⟩

/-- The **badly approximable Dirichlet spectrum**
$\mathbb{D}_{d,N}^{BA} := \{ \limsup_{n \to \infty} N(\beta_n(v)) \mid
v \text{ badly approximable} \}$. -/
def badlyApproximableDirichletSpectrum (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) : Set ℝ :=
  {x : ℝ | ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
    IsBestApproxSeq N v q p ∧ IsBadlyApproximableVec N v ∧
    x = limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop}

/-- Definitional unfolding of `TauCeti.badlyApproximableDirichletSpectrum`. -/
theorem badlyApproximableDirichletSpectrum_def (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) :
    badlyApproximableDirichletSpectrum d N =
      {x : ℝ | ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
        IsBestApproxSeq N v q p ∧ IsBadlyApproximableVec N v ∧
        x = limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop} := rfl

/-- Membership characterization of `TauCeti.badlyApproximableDirichletSpectrum`. -/
@[simp, grind =]
theorem mem_badlyApproximableDirichletSpectrum_iff (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ))
    (x : ℝ) :
    x ∈ badlyApproximableDirichletSpectrum d N ↔
      ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
        IsBestApproxSeq N v q p ∧ IsBadlyApproximableVec N v ∧
        x = limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop := Iff.rfl

/-- For a definite seminorm `N`, `TauCeti.badlyApproximableDirichletSpectrum d N` coincides with
the set of $\limsup_{T \to \infty} T^{1/d} \min_{1 \le q \le T} \langle q v \rangle_N$ over
badly approximable vectors `v`. -/
theorem badlyApproximableDirichletSpectrum_eq_limsup_rpow_mul_minLatticeDist {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite) :
    badlyApproximableDirichletSpectrum d N =
      {x : ℝ | ∃ v : Fin d → ℝ, IsBadlyApproximableVec N v ∧
        x = limsup (fun T : ℝ ↦ T ^ (1 / (d : ℝ)) * minLatticeDist N v T) atTop} := by
  ext x
  refine ⟨fun ⟨v, _, _, hqp, hva, hxr⟩ ↦
      ⟨v, hva, hxr ▸ hqp.limsup_rpow_mul_minLatticeDist_eq_norm_longDisplacement.symm⟩,
    fun ⟨v, hva, hxr⟩ ↦ ?_⟩
  obtain ⟨q, p, hqp⟩ := exists_isBestApproxSeq hN hva.not_mem_ratVecSet
  exact ⟨v, q, p, hqp, hva, hxr ▸ hqp.limsup_rpow_mul_minLatticeDist_eq_norm_longDisplacement⟩

/-- The **limiting Dirichlet spectrum**
$\mathbb{D}_{d,N}^{\lim} := \{ \lim_{n \to \infty} N(\beta_n(v)) \mid
v \in \mathbb{R}^d \setminus \mathbb{Q}^d \text{ with limit existing} \}$. -/
def limDirichletSpectrum (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) : Set ℝ :=
  {L : ℝ | ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
    IsBestApproxSeq N v q p ∧
    Tendsto (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop (𝓝 L)}

/-- Definitional unfolding of `TauCeti.limDirichletSpectrum`. -/
theorem limDirichletSpectrum_def (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) :
    limDirichletSpectrum d N =
      {L : ℝ | ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
        IsBestApproxSeq N v q p ∧
        Tendsto (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop (𝓝 L)} := rfl

/-- Membership characterization of `TauCeti.limDirichletSpectrum`. -/
@[simp, grind =]
theorem mem_limDirichletSpectrum_iff (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) (L : ℝ) :
    L ∈ limDirichletSpectrum d N ↔
      ∃ (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ),
        IsBestApproxSeq N v q p ∧
        Tendsto (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop (𝓝 L) := Iff.rfl

/-- If `v` is Dirichlet converging and `(q, p)` is a best approximation sequence for `v`, then
its `limsup` belongs to `TauCeti.limDirichletSpectrum`. -/
theorem IsDirichletConverging.limsup_mem_limDirichletSpectrum {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ} (hconv : IsDirichletConverging N v)
    {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ} (hqp : IsBestApproxSeq N v q p) :
    limsup (fun n : ℕ ↦ N (longDisplacement d v q p n)) atTop ∈ limDirichletSpectrum d N := by
  obtain ⟨L, hL⟩ := hqp.isDirichletConverging_iff.mp hconv
  rw [hL.limsup_eq]; exact ⟨v, q, p, hqp, hL⟩

/-- The badly approximable Dirichlet spectrum is contained in the Dirichlet spectrum:
$\mathbb{D}_{d,N}^{BA} \subseteq \mathbb{D}_{d,N}$. -/
theorem badlyApproximableDirichletSpectrum_subset_dirichletSpectrum (d : ℕ)
    (N : Seminorm ℝ (Fin d → ℝ)) :
    badlyApproximableDirichletSpectrum d N ⊆ dirichletSpectrum d N :=
  fun _ ⟨v, q, p, hqp, _, hx⟩ ↦ ⟨v, q, p, hqp, hx⟩

/-- The limiting Dirichlet spectrum is contained in the Dirichlet spectrum:
$\mathbb{D}_{d,N}^{\lim} \subseteq \mathbb{D}_{d,N}$. -/
theorem limDirichletSpectrum_subset_dirichletSpectrum (d : ℕ)
    (N : Seminorm ℝ (Fin d → ℝ)) :
    limDirichletSpectrum d N ⊆ dirichletSpectrum d N :=
  fun _ ⟨v, q, p, hqp, hL⟩ ↦ ⟨v, q, p, hqp, hL.limsup_eq.symm⟩

/-- Every element of `TauCeti.dirichletSpectrum d N` lies in `[0, asympDirichletConst N]`. -/
theorem dirichletSpectrum_subset_Icc_asympDirichletConst (d : ℕ)
    (N : Seminorm ℝ (Fin d → ℝ)) :
    dirichletSpectrum d N ⊆ Set.Icc 0 (asympDirichletConst N) := by
  rintro x ⟨v, q, p, hqp, rfl⟩
  refine ⟨le_limsup_of_frequently_le
    (Eventually.frequently (Eventually.of_forall fun _ ↦ apply_nonneg N _))
    hqp.isBoundedUnder_norm_longDisplacement, ?_⟩
  rw [← hqp.limsup_rpow_mul_minLatticeDist_eq_norm_longDisplacement]
  exact le_csSup (bddAbove_asympDirichletSet N) ⟨v, hqp.not_mem_ratVecSet, rfl⟩

/-- Every element of `TauCeti.dirichletSpectrum d N` lies in `[0, uniformDirichletConst N]`. -/
theorem dirichletSpectrum_subset_Icc (d : ℕ) (N : Seminorm ℝ (Fin d → ℝ)) :
    dirichletSpectrum d N ⊆ Set.Icc 0 (uniformDirichletConst N) :=
  (dirichletSpectrum_subset_Icc_asympDirichletConst d N).trans
    (Set.Icc_subset_Icc_right (asympDirichletConst_le_uniformDirichletConst N))

end DirichletSpectra

/-! ### Section 4: Approximation Cylinders and Unbounded Denominator Ratio Criterion -/

section ApproxCylinder

private lemma seminorm_le_sum_norm_local {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    N x ≤ (∑ i : Fin d, N (Pi.single i (1 : ℝ))) * ‖x‖ := by
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc N x = N (∑ i : Fin d, x i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hx]
    _ ≤ ∑ i : Fin d, N (x i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = ∑ i : Fin d, |x i| * N (Pi.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖x‖ * N (Pi.single i (1 : ℝ)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg N _)
    _ = (∑ i : Fin d, N (Pi.single i (1 : ℝ))) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma continuous_seminorm {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : Continuous N := by
  let C : ℝ := ∑ i : Fin d, N (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
  have htri (a b : Fin d → ℝ) : N a - N b ≤ N (a - b) := by
    have h := map_add_le_add N (a - b) b; rw [sub_add_cancel] at h; linarith
  exact (abs_sub_le_iff.mpr ⟨htri x y, by rw [map_sub_rev N x y]; exact htri y x⟩).trans
    (seminorm_le_sum_norm_local N (x - y))

/-- The **approximation cylinder** of length `E` and radius `R` along `u : Fin d → ℝ`:
$\{(\alpha, y) \in \mathbb{R} \times \mathbb{R}^d \mid 0 \le \alpha \le E \text{ and }
N(\alpha u - y) \le R\}$. -/
def approxCylinder {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) (E R : ℝ) :
    Set (ℝ × (Fin d → ℝ)) :=
  {z : ℝ × (Fin d → ℝ) | 0 ≤ z.1 ∧ z.1 ≤ E ∧ N (z.1 • u - z.2) ≤ R}

/-- Definitional unfolding of `TauCeti.approxCylinder`. -/
theorem approxCylinder_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) (E R : ℝ) :
    approxCylinder N u E R =
      {z : ℝ × (Fin d → ℝ) | 0 ≤ z.1 ∧ z.1 ≤ E ∧ N (z.1 • u - z.2) ≤ R} := rfl

/-- Membership characterization of `TauCeti.approxCylinder`. -/
@[simp, grind =]
theorem mem_approxCylinder_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ)
    (E R : ℝ) (z : ℝ × (Fin d → ℝ)) :
    z ∈ approxCylinder N u E R ↔ 0 ≤ z.1 ∧ z.1 ≤ E ∧ N (z.1 • u - z.2) ≤ R := Iff.rfl

/-- Unconditionally, the strictly open cylinder `{z | 0 < z.1 ∧ z.1 < E ∧ N (z.1 • u - z.2) < R}`
is contained in `interior (approxCylinder N u E R)`. -/
theorem strictApproxCylinder_subset_interior_approxCylinder {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) (E R : ℝ) :
    {z : ℝ × (Fin d → ℝ) | 0 < z.1 ∧ z.1 < E ∧ N (z.1 • u - z.2) < R} ⊆
      interior (approxCylinder N u E R) := by
  have hcont : Continuous (fun z : ℝ × (Fin d → ℝ) ↦ N (z.1 • u - z.2)) :=
    (continuous_seminorm N).comp ((continuous_fst.smul continuous_const).sub continuous_snd)
  have hopen : IsOpen {z : ℝ × (Fin d → ℝ) | 0 < z.1 ∧ z.1 < E ∧ N (z.1 • u - z.2) < R} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt hcont continuous_const))
  exact interior_maximal (fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hopen

/-- In positive dimension `d ≥ 1` and for a definite seminorm `N`, the topological interior of
`TauCeti.approxCylinder N u E R` equals
`{z | 0 < z.1 ∧ z.1 < E ∧ N (z.1 • u - z.2) < R}`. -/
theorem interior_approxCylinder_eq {d : ℕ} [NeZero d] {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) (u : Fin d → ℝ) (E R : ℝ) :
    interior (approxCylinder N u E R) =
      {z : ℝ × (Fin d → ℝ) | 0 < z.1 ∧ z.1 < E ∧ N (z.1 • u - z.2) < R} := by
  refine Set.Subset.antisymm ?_ (strictApproxCylinder_subset_interior_approxCylinder N u E R)
  intro z hz
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hz_mem : z ∈ approxCylinder N u E R := interior_subset hz
  have hball_fst {s : ℝ} (hs : |s| < δ) : (z.1 + s, z.2) ∈ approxCylinder N u E R := by
    refine hball ?_; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hs, by simpa using hδ_pos⟩
  have hball_snd {y : Fin d → ℝ} (hy : ‖y‖ < δ) : (z.1, z.2 - y) ∈ approxCylinder N u E R := by
    refine hball ?_; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hδ_pos, by simpa [dist_eq_norm] using hy⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    have hz1 : z.1 = 0 := le_antisymm (not_lt.mp hle) hz_mem.1
    have hm := (hball_fst (s := -δ / 2) (by rw [abs_of_neg (by linarith)]; linarith)).1
    dsimp at hm; linarith
  · by_contra hle
    have hz1 : z.1 = E := le_antisymm hz_mem.2.1 (not_lt.mp hle)
    have hm := (hball_fst (s := δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith)).2.1
    dsimp at hm; linarith
  · refine lt_of_le_of_ne hz_mem.2.2 fun heq ↦ ?_
    by_cases hw : z.1 • u - z.2 = 0
    · have hR0 : R = 0 := by rw [← heq, hw, map_zero]
      let e₀ : Fin d → ℝ := Pi.single 0 (1 : ℝ)
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congr_fun h0 0
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, Pi.norm_single]
      have hnorm : ‖(δ / 2) • e₀‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg (half_pos hδ_pos).le, he₀_norm, mul_one]; linarith
      have hm := (hball_snd hnorm).2.2
      have hvec : z.1 • u - (z.2 - (δ / 2) • e₀) = (δ / 2) • e₀ := by
        calc z.1 • u - (z.2 - (δ / 2) • e₀) = (z.1 • u - z.2) + (δ / 2) • e₀ := by abel
          _ = (δ / 2) • e₀ := by rw [hw, zero_add]
      have hpos_N : 0 < N ((δ / 2) • e₀) :=
        hN.pos_of_ne_zero (smul_ne_zero (half_pos hδ_pos).ne' he₀_ne)
      dsimp at hm; rw [hvec, hR0] at hm; linarith
    · let w : Fin d → ℝ := z.1 • u - z.2
      have hR_pos : 0 < R := heq ▸ hN.pos_of_ne_zero hw
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let t : ℝ := min (1 / 2) (δ / (2 * ‖w‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
      have htw : t * ‖w‖ ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hw_pos.le).trans_eq
          (by field_simp [hw_pos.ne'])
      have hnorm : ‖t • w‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; linarith
      have hm := (hball_snd hnorm).2.2
      have hvec : z.1 • u - (z.2 - t • w) = (1 + t) • w := by dsimp [w]; module
      have hN' : N (z.1 • u - (z.2 - t • w)) = (1 + t) * R := by
        rw [hvec, map_smul_eq_mul, Real.norm_of_nonneg (by linarith), heq]
      dsimp at hm; nlinarith

/-- The $n$th **best approximation cylinder**
$\Pi_n(v) := \{ (\alpha, y) \in \mathbb{R} \times \mathbb{R}^d \mid
0 \le \alpha \le q_n \text{ and } N(\alpha v - y) \le N(q_{n-1} v - p_{n-1}) \}$. -/
def bestApproxCylinder {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (n : ℕ) : Set (ℝ × (Fin d → ℝ)) :=
  approxCylinder N v (q n) (N ((q (n - 1) : ℝ) • v - fun i ↦ (p (n - 1) i : ℝ)))

/-- Definitional unfolding of `TauCeti.bestApproxCylinder`. -/
theorem bestApproxCylinder_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (n : ℕ) :
    bestApproxCylinder N v q p n =
      approxCylinder N v (q n) (N ((q (n - 1) : ℝ) • v - fun i ↦ (p (n - 1) i : ℝ))) := rfl

/-- Membership characterization of `TauCeti.bestApproxCylinder`. -/
@[simp, grind =]
theorem mem_bestApproxCylinder_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (n : ℕ) (z : ℝ × (Fin d → ℝ)) :
    z ∈ bestApproxCylinder N v q p n ↔
      0 ≤ z.1 ∧ z.1 ≤ (q n : ℝ) ∧
        N (z.1 • v - z.2) ≤ N ((q (n - 1) : ℝ) • v - fun i ↦ (p (n - 1) i : ℝ)) := Iff.rfl

/-- **Cylinder criterion for best approximations**: if `q 0 = 1`, `q` is strictly increasing,
the approximation errors `N (q n • v - p n)` strictly decrease for `n ≥ 1`, and the interior of
every `bestApproxCylinder N v q p n` (`n ≥ 1`) avoids all integer points `ℤ × (Fin d → ℤ)`, then
`v ∉ ratVecSet d` and `(q, p)` is a best approximation sequence for `v` (for every seminorm `N`).
-/
theorem isBestApproxSeq_of_disjoint_interior_bestApproxCylinder {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (hq0 : q 0 = 1) (hq_lt : ∀ n : ℕ, q n < q (n + 1))
    (hdec : ∀ n : ℕ, 1 ≤ n →
      N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) <
        N ((q (n - 1) : ℝ) • v - fun i ↦ (p (n - 1) i : ℝ)))
    (hdisj : ∀ n : ℕ, 1 ≤ n →
      Disjoint (interior (bestApproxCylinder N v q p n))
        (Set.range fun z : ℤ × (Fin d → ℤ) ↦ ((z.1 : ℝ), fun i ↦ (z.2 i : ℝ)))) :
    v ∉ ratVecSet d ∧ IsBestApproxSeq N v q p := by
  have h1q : ∀ n : ℕ, 1 ≤ q n := fun n ↦ by
    induction n with
    | zero => simp [hq0]
    | succ k ih => exact ih.trans (hq_lt k).le
  have hcontr {n Q : ℕ} (hQ1 : 1 ≤ Q) (hQlt : Q < q (n + 1))
      (hlt : latticeDist N ((Q : ℝ) • v) <
        N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ))) : False := by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
    have hmem : ((Q : ℝ), fun i ↦ (s i : ℝ)) ∈ interior (bestApproxCylinder N v q p (n + 1)) := by
      rw [bestApproxCylinder_def]
      refine strictApproxCylinder_subset_interior_approxCylinder N v _ _ ⟨?_, ?_, ?_⟩
      · dsimp; exact_mod_cast hQ1
      · dsimp; exact_mod_cast hQlt
      · simpa using hs
    exact (hdisj (n + 1) (Nat.le_add_left 1 n)).notMem_of_mem_left hmem
      ⟨((Q : ℤ), s), by simp⟩
  have hnorm_eq : ∀ n : ℕ,
      N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) = latticeDist N ((q n : ℝ) • v) := fun n ↦
    le_antisymm (by by_contra hlt; exact hcontr (h1q n) (hq_lt n) (not_le.mp hlt))
      (latticeDist_le N _ (p n))
  have hleast : ∀ n : ℕ, IsLeast {Q : ℕ | 1 ≤ Q ∧
      latticeDist N ((Q : ℝ) • v) < latticeDist N ((q n : ℝ) • v)} (q (n + 1)) := by
    intro n
    refine ⟨⟨h1q (n + 1), ?_⟩, fun Q ⟨hQ1, hQlt⟩ ↦ ?_⟩
    · rw [← hnorm_eq (n + 1), ← hnorm_eq n]
      simpa using hdec (n + 1) (Nat.le_add_left 1 n)
    · by_contra hQ_lt
      exact hcontr hQ1 (not_le.mp hQ_lt) (by rwa [hnorm_eq n])
  have hseq : IsBestApproxSeq N v q p := ⟨hq0, hq_lt, hleast, hnorm_eq⟩
  exact ⟨hseq.not_mem_ratVecSet, hseq⟩

/-- **Non-BA denominator growth criterion**: if `v` has a best approximation sequence with
unbounded consecutive denominator ratios `q (n + 1) / q n`, then `v` is not badly approximable. -/
theorem not_isBadlyApproximableVec_of_unbounded_den_ratio {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {v : Fin d → ℝ} {q : ℕ → ℕ} {p : ℕ → Fin d → ℤ}
    (h : IsBestApproxSeq N v q p)
    (hunbdd : ¬ BddAbove (Set.range fun n : ℕ ↦ (q (n + 1) : ℝ) / (q n : ℝ))) :
    ¬ IsBadlyApproximableVec N v := by
  intro hba
  have hne : NeZero d := h.neZero_dim
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨c, hc, hbd⟩ := h.isBadlyApproximableVec_iff_exists_pos_le_norm_shortDisplacement.mp hba
  apply hunbdd
  refine ⟨max ((q 1 : ℝ) / (q 0 : ℝ)) ((uniformDirichletConst N / c) ^ (d : ℝ)), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases n with _ | k
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    have hqn_nn : (0 : ℝ) ≤ (q (k + 2) : ℝ) / (q (k + 1) : ℝ) := by positivity
    have hmul : ((q (k + 2) : ℝ) / (q (k + 1) : ℝ)) ^ (1 / (d : ℝ)) * c ≤
        uniformDirichletConst N := by
      calc ((q (k + 2) : ℝ) / (q (k + 1) : ℝ)) ^ (1 / (d : ℝ)) * c
            ≤ ((q (k + 2) : ℝ) / (q (k + 1) : ℝ)) ^ (1 / (d : ℝ)) *
                N (shortDisplacement d v q p (k + 1)) :=
              mul_le_mul_of_nonneg_left (hbd (k + 1) (Nat.le_add_left 1 k))
                (Real.rpow_nonneg hqn_nn _)
        _ = N (longDisplacement d v q p (k + 1)) := by
            rw [h.longDisplacement_eq_rpow_div_smul_shortDisplacement (k + 1), map_smul_eq_mul,
              Real.norm_of_nonneg (Real.rpow_nonneg hqn_nn _)]
        _ ≤ uniformDirichletConst N := h.norm_longDisplacement_le_uniformDirichletConst (k + 1)
    have hrpow_le : ((q (k + 2) : ℝ) / (q (k + 1) : ℝ)) ^ (1 / (d : ℝ)) ≤
        uniformDirichletConst N / c := (le_div_iff₀ hc).mpr hmul
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hqn_nn _) hrpow_le hd_pos.le
    rw [← Real.rpow_mul hqn_nn, one_div_mul_cancel hd_pos.ne', Real.rpow_one] at hpow
    exact hpow

end ApproxCylinder

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

private lemma latticeDist_finTwo_zero_snd (t : ℝ) :
    latticeDist (normSeminorm ℝ (Fin 2 → ℝ)) ![0, t] = |t - round t| := by
  have hnorm_zero_snd (x : ℝ) : ‖![0, x]‖ = |x| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![0, x] 1
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · refine (latticeDist_le _ _ ![0, round t]).trans_eq ?_
    have hvec : ![0, t] - (fun i : Fin 2 ↦ (![0, round t] i : ℝ)) = ![0, t - round t] := by
      ext i; fin_cases i <;> simp
    change ‖![0, t] - fun i : Fin 2 ↦ (![0, round t] i : ℝ)‖ = |t - round t|
    rw [hvec, hnorm_zero_snd]
  · rintro _ ⟨p, rfl⟩
    change |t - round t| ≤ ‖![0, t] - fun i ↦ (p i : ℝ)‖
    have hpi := norm_le_pi_norm (![0, t] - (fun i : Fin 2 ↦ (p i : ℝ))) 1
    exact (round_le t (p 1)).trans (by simpa [Real.norm_eq_abs] using hpi)

/-- Along any best approximation sequence for `![0, √2]` in `Fin 2 → ℝ` with the supremum
norm, the long displacement norms converge to `0`. -/
theorem tendsto_norm_longDisplacement_finTwo_zero_sqrtTwo {q : ℕ → ℕ} {p : ℕ → Fin 2 → ℤ}
    (h : IsBestApproxSeq (normSeminorm ℝ (Fin 2 → ℝ)) ![0, Real.sqrt 2] q p) :
    Tendsto (fun n : ℕ ↦
      normSeminorm ℝ (Fin 2 → ℝ) (longDisplacement 2 ![0, Real.sqrt 2] q p n)) atTop (𝓝 0) := by
  let N := normSeminorm ℝ (Fin 2 → ℝ)
  let v : Fin 2 → ℝ := ![0, Real.sqrt 2]
  have hdist (k : ℕ) :
      latticeDist N ((k : ℝ) • v) = |(k : ℝ) * Real.sqrt 2 - round ((k : ℝ) * Real.sqrt 2)| := by
    have hsmul : (k : ℝ) • v = ![0, (k : ℝ) * Real.sqrt 2] := by
      ext i; fin_cases i <;> simp [v]
    rw [hsmul, latticeDist_finTwo_zero_snd]
  have hle (n : ℕ) :
      N (longDisplacement 2 v q p n) ≤ (q (n + 1) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h2q : 2 ≤ q (n + 1) := (by omega : 2 ≤ n + 1 + 1).trans (h.den_ge_succ (n + 1))
    let M : ℕ := q (n + 1) - 1
    have hM_pos : 0 < M := by omega
    obtain ⟨k, hk_pos, hk_le, hk_err⟩ := Real.exists_nat_abs_mul_sub_round_le (Real.sqrt 2) hM_pos
    have hk_lt : k < q (n + 1) := by omega
    have hdist_le : latticeDist N ((q n : ℝ) • v) ≤ latticeDist N ((k : ℝ) • v) := by
      by_contra hlt
      exact hk_lt.not_ge ((h.isLeast_den_succ n).2 ⟨hk_pos, not_le.mp hlt⟩)
    have hM1 : (M : ℝ) + 1 = q (n + 1) := by exact_mod_cast (by omega : M + 1 = q (n + 1))
    rw [hM1] at hk_err
    have hq_pos : (0 : ℝ) < q (n + 1) := by exact_mod_cast h.one_le_den (n + 1)
    have hpow_nn : (0 : ℝ) ≤ (q (n + 1) : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hq_pos.le _
    rw [h.norm_longDisplacement_eq n, show (1 / ((2 : ℕ) : ℝ)) = (1 / 2 : ℝ) by norm_num]
    calc (q (n + 1) : ℝ) ^ (1 / 2 : ℝ) * latticeDist N ((q n : ℝ) • v)
          ≤ (q (n + 1) : ℝ) ^ (1 / 2 : ℝ) * latticeDist N ((k : ℝ) • v) :=
              mul_le_mul_of_nonneg_left hdist_le hpow_nn
      _ ≤ (q (n + 1) : ℝ) ^ (1 / 2 : ℝ) * (1 / (q (n + 1) : ℝ)) := by
            rw [hdist k]; exact mul_le_mul_of_nonneg_left hk_err hpow_nn
      _ = (q (n + 1) : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [one_div (q (n + 1) : ℝ), ← Real.rpow_neg_one (q (n + 1) : ℝ),
              ← Real.rpow_add hq_pos, show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num]
  have htend_rhs : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (h.tendsto_den_atTop.comp (tendsto_add_atTop_nat 1)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun n ↦ apply_nonneg N _) hle

/-- Zero lies in the limiting Dirichlet spectrum on `Fin 2 → ℝ` with `normSeminorm ℝ (Fin 2 → ℝ)`.
-/
theorem zero_mem_limDirichletSpectrum_finTwo :
    (0 : ℝ) ∈ limDirichletSpectrum 2 (normSeminorm ℝ (Fin 2 → ℝ)) := by
  have hv : (![0, Real.sqrt 2] : Fin 2 → ℝ) ∉ ratVecSet 2 := fun h ↦ by
    obtain ⟨r, hr⟩ := h 1; exact irrational_sqrt_two ⟨r, hr.symm⟩
  obtain ⟨q, p, hqp⟩ := exists_isBestApproxSeq (Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)) hv
  exact ⟨![0, Real.sqrt 2], q, p, hqp, tendsto_norm_longDisplacement_finTwo_zero_sqrtTwo hqp⟩

/-- `![0, √2]` is not badly approximable in `Fin 2 → ℝ` with `normSeminorm ℝ (Fin 2 → ℝ)`. -/
theorem not_isBadlyApproximableVec_finTwo_zero_sqrtTwo :
    ¬ IsBadlyApproximableVec (normSeminorm ℝ (Fin 2 → ℝ)) ![0, Real.sqrt 2] := by
  intro hba
  obtain ⟨q, p, hqp⟩ := exists_isBestApproxSeq (Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ))
    hba.not_mem_ratVecSet
  obtain ⟨c, hc, hbd⟩ := hqp.isBadlyApproximableVec_iff_exists_pos_le_norm_shortDisplacement.mp hba
  have hev := (tendsto_norm_longDisplacement_finTwo_zero_sqrtTwo hqp).eventually (gt_mem_nhds hc)
  obtain ⟨n, hn1, hnlt⟩ := ((eventually_ge_atTop 1).and hev).exists
  exact (hbd n hn1).not_gt ((hqp.norm_shortDisplacement_lt_longDisplacement n).trans hnlt)

/-- `2` does not belong to `dirichletSpectrum 2 (normSeminorm ℝ (Fin 2 → ℝ))`. -/
theorem two_not_mem_dirichletSpectrum_finTwo :
    (2 : ℝ) ∉ dirichletSpectrum 2 (normSeminorm ℝ (Fin 2 → ℝ)) := by
  intro hmem
  have hle : (2 : ℝ) ≤ uniformDirichletConst (normSeminorm ℝ (Fin 2 → ℝ)) :=
    (dirichletSpectrum_subset_Icc 2 (normSeminorm ℝ (Fin 2 → ℝ)) hmem).2
  linarith [uniformDirichletConst_normSeminorm_le_one 2]

/-- In dimension `1` with `normSeminorm ℝ (Fin 1 → ℝ)`, `fun _ ↦ √2` is badly approximable. -/
theorem isBadlyApproximableVec_finOne_sqrtTwo :
    IsBadlyApproximableVec (normSeminorm ℝ (Fin 1 → ℝ)) (fun _ ↦ Real.sqrt 2) :=
  (isBadlyApproximableVec_finOne_normSeminorm_iff _).mpr badlyApproximable_sqrt_two

end ConcreteWitnesses

end TauCeti
