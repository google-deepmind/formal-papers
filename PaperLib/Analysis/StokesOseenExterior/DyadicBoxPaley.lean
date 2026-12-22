module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
public import PaperLib.Analysis.StokesOseenExterior.SliceMultiplier

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# $d$-Dimensional Sharp Dyadic Littlewood–Paley Decomposition

This module proves the forward and reverse $d$-dimensional sharp dyadic Littlewood–Paley
square-function inequalities on $\mathbb{R}^d$ for every complex Hilbert space $F$ and exponent
$1 < p < \infty$:

1. **Product dyadic boxes**: pairwise disjoint boxes
   $R_\alpha = \prod_{j=0}^{d-1} I_{\alpha_j} \subseteq \mathbb{R}_*^d$ indexed by
   $\alpha : \mathrm{Fin}\, d \to \mathbb{Z} \times \mathrm{Bool}$, partitioning the full-measure
   open set $\mathbb{R}_*^d$, together with monotone finite box exhaustions `boxFinset`.
2. **Forward sharp dyadic Littlewood–Paley inequality**: iterating the Hilbert-space-valued
   coordinate sharp dyadic bound `exists_eLpNorm_sharpDyadicCoord_le` across coordinates
   $k = 0, \dots, d$ via $\ell^2$-valued packing yields
   $\bigl\|\bigl(\sum_\alpha \|\Delta_\alpha f\|^2\bigr)^{1/2}\bigr\|_p \le C \|f\|_p$.
3. **Reverse sharp dyadic Littlewood–Paley inequality**: self-adjoint orthogonality of the sharp
   box projections $\Delta_\alpha$, strong $L^2$ convergence of finite partial sums, Cauchy–Schwarz,
   and $L^p$–$L^{p'}$ duality yield
   $\|f\|_p \le C \bigl\|\bigl(\sum_\alpha \|\Delta_\alpha f\|^2\bigr)^{1/2}\bigr\|_p$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal FourierTransform NNReal Topology

/-! ### Full-Measure Nonzero-Coordinate Set and Product Dyadic Boxes -/

section DyadicBoxes

/-- The complement of the nonzero-coordinate set $\mathbb{R}_*^d$ is a union of coordinate
hyperplanes and therefore has Lebesgue measure zero. -/
theorem volume_compl_nonZeroCoordSet (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (nonZeroCoordSet d)ᶜ = 0 := by
  cases d with
  | zero =>
    have hempty : (nonZeroCoordSet 0)ᶜ = ∅ := by
      ext ξ
      simp [nonZeroCoordSet_def]
    rw [hempty, measure_empty]
  | succ n =>
    have hcov : (nonZeroCoordSet (n + 1))ᶜ =
        ⋃ j : Fin (n + 1), {ξ : EuclideanSpace ℝ (Fin (n + 1)) | ξ j = 0} := by
      ext ξ
      simp [nonZeroCoordSet_def]
    rw [hcov, measure_iUnion_null_iff]
    intro j
    exact (quasiMeasurePreserving_eval_coord j).preimage_null Real.volume_singleton

/-- The $d$-dimensional sharp dyadic box $R_\alpha = \prod_{j=0}^{d-1} I_{\alpha_j}$. -/
def dyadicBox {d : ℕ} (α : Fin d → ℤ × Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ j : Fin d, ξ j ∈ dyadicInterval1D (α j)}

@[simp]
lemma mem_dyadicBox {d : ℕ} {α : Fin d → ℤ × Bool} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ dyadicBox α ↔ ∀ j : Fin d, ξ j ∈ dyadicInterval1D (α j) := Iff.rfl

lemma measurableSet_dyadicBox {d : ℕ} (α : Fin d → ℤ × Bool) :
    MeasurableSet (dyadicBox α) := by
  have heq : dyadicBox α = ⋂ j : Fin d, (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ j) ⁻¹'
      dyadicInterval1D (α j) := by
    ext ξ
    simp [mem_dyadicBox]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_dyadicInterval1D (α j)).preimage
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable

lemma pairwiseDisjoint_dyadicBox {d : ℕ} :
    Pairwise (Function.onFun Disjoint (dyadicBox (d := d))) := by
  intro α β hne
  rw [Function.onFun, Set.disjoint_left]
  intro ξ hα hβ
  apply hne
  funext j
  by_contra hne_j
  exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicInterval1D hne_j) (hα j) (hβ j)

lemma dyadicBox_subset_nonZeroCoordSet {d : ℕ} (α : Fin d → ℤ × Bool) :
    dyadicBox α ⊆ nonZeroCoordSet d :=
  fun _ hξ ↦ mem_nonZeroCoordSet.2 fun j ↦ mem_dyadicInterval1D_ne_zero (hξ j)

lemma exists_unique_mem_dyadicBox {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ nonZeroCoordSet d) :
    ∃! α : Fin d → ℤ × Bool, ξ ∈ dyadicBox α := by
  have hcoord : ∀ j : Fin d, ∃ ι : ℤ × Bool, ξ j ∈ dyadicInterval1D ι := fun j ↦
    (exists_unique_mem_dyadicInterval1D (mem_nonZeroCoordSet.1 hξ j)).exists
  choose α hα using hcoord
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicBox hne) hβ hα

/-- Monotone finite exhaustion of the sharp dyadic index set $\mathrm{Fin}\, k \to \mathbb{Z}
\times \mathrm{Bool}$. -/
def boxFinset (k N : ℕ) : Finset (Fin k → ℤ × Bool) :=
  Fintype.piFinset fun _ : Fin k ↦
    Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ (Finset.univ : Finset Bool)

@[simp]
lemma mem_boxFinset {k N : ℕ} {α : Fin k → ℤ × Bool} :
    α ∈ boxFinset k N ↔ ∀ i : Fin k, -(N : ℤ) ≤ (α i).1 ∧ (α i).1 ≤ (N : ℤ) := by
  simp [boxFinset, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_Icc]

lemma boxFinset_mono {k : ℕ} : Monotone (boxFinset k) := by
  intro N₁ N₂ hN α hα
  rw [mem_boxFinset] at hα ⊢
  intro i
  obtain ⟨h1, h2⟩ := hα i
  omega

lemma exists_mem_boxFinset {k : ℕ} (α : Fin k → ℤ × Bool) :
    ∃ N : ℕ, α ∈ boxFinset k N := by
  refine ⟨Finset.univ.sup fun i : Fin k ↦ (α i).1.natAbs, ?_⟩
  rw [mem_boxFinset]
  intro i
  have hi : (α i).1.natAbs ≤ Finset.univ.sup fun j : Fin k ↦ (α j).1.natAbs :=
    Finset.le_sup (f := fun j : Fin k ↦ (α j).1.natAbs) (Finset.mem_univ i)
  omega

lemma tsum_eq_iSup_boxFinset (k : ℕ) (u : (Fin k → ℤ × Bool) → ℝ≥0∞) :
    (∑' α : Fin k → ℤ × Bool, u α) = ⨆ N : ℕ, ∑ α ∈ boxFinset k N, u α := by
  rw [tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun N ↦ le_iSup_of_le (boxFinset k N) le_rfl)
  let N : ℕ := s.sup fun α ↦ Finset.univ.sup fun i : Fin k ↦ (α i).1.natAbs
  refine le_iSup_of_le N (Finset.sum_le_sum_of_subset fun α hα ↦ ?_)
  rw [mem_boxFinset]
  intro i
  have h1 : (α i).1.natAbs ≤ N :=
    (Finset.le_sup (f := fun j : Fin k ↦ (α j).1.natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun β ↦ Finset.univ.sup fun j : Fin k ↦ (β j).1.natAbs) hα)
  omega

/-- Frequency region restricting the first $k \le d$ coordinates to the sharp dyadic intervals
indexed by $\alpha : \mathrm{Fin}\, k \to \mathbb{Z} \times \mathrm{Bool}$. -/
def dyadicPrefixSet {d : ℕ} (k : ℕ) (hk : k ≤ d) (α : Fin k → ℤ × Bool) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i : Fin k, ξ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ∈ dyadicInterval1D (α i)}

@[simp]
lemma mem_dyadicPrefixSet {d k : ℕ} {hk : k ≤ d} {α : Fin k → ℤ × Bool}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ dyadicPrefixSet k hk α ↔
      ∀ i : Fin k, ξ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ∈ dyadicInterval1D (α i) := Iff.rfl

lemma measurableSet_dyadicPrefixSet {d : ℕ} (k : ℕ) (hk : k ≤ d) (α : Fin k → ℤ × Bool) :
    MeasurableSet (dyadicPrefixSet k hk α) := by
  have heq : dyadicPrefixSet k hk α =
      ⋂ i : Fin k, (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ⁻¹'
        dyadicInterval1D (α i) := by
    ext ξ
    simp [mem_dyadicPrefixSet]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_dyadicInterval1D (α i)).preimage
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).measurable

private lemma dyadicPrefixSet_zero {d : ℕ} (α : Fin 0 → ℤ × Bool) :
    dyadicPrefixSet (d := d) 0 (Nat.zero_le d) α = Set.univ := by
  ext ξ
  simp [mem_dyadicPrefixSet]

private lemma dyadicPrefixSet_snoc {d k : ℕ} (hk : k + 1 ≤ d) (α : Fin k → ℤ × Bool)
    (ι : ℤ × Bool) :
    dyadicPrefixSet (d := d) (k + 1) hk (Fin.snoc α ι) =
      dyadicPrefixSet k (Nat.le_of_succ_le hk) α ∩
        {ξ : EuclideanSpace ℝ (Fin d) | ξ ⟨k, hk⟩ ∈ dyadicInterval1D ι} := by
  ext ξ
  simp only [mem_dyadicPrefixSet, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := h i.castSucc
      simpa [Fin.snoc_castSucc] using hi
    · have hl := h (Fin.last k)
      simpa [Fin.snoc_last] using hl
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using h2
    · simpa [Fin.snoc_castSucc] using h1 j

private lemma dyadicPrefixSet_self {d : ℕ} (α : Fin d → ℤ × Bool) :
    dyadicPrefixSet (d := d) d le_rfl α = dyadicBox α := by
  ext ξ
  simp [mem_dyadicPrefixSet, mem_dyadicBox]

end DyadicBoxes

/-! ### Forward and Reverse Sharp Dyadic Littlewood–Paley Inequalities -/

section SharpDyadicPaley

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- Sharp dyadic prefix projection restricting the first $k \le d$ frequency coordinates to
$\alpha : \mathrm{Fin}\, k \to \mathbb{Z} \times \mathrm{Bool}$. -/
@[expose]
def dyadicPrefixProj {d : ℕ} (k : ℕ) (hk : k ≤ d) (α : Fin k → ℤ × Bool) :
    Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierMultiplierCLM F
    (indicatorSymbolLp (dyadicPrefixSet k hk α) (measurableSet_dyadicPrefixSet k hk α))

variable (F) in
/-- Full $d$-dimensional sharp dyadic box projection $\Delta_\alpha$ onto the dyadic box
$R_\alpha \subseteq \mathbb{R}_*^d$. -/
def dyadicBoxProj {d : ℕ} (α : Fin d → ℤ × Bool) :
    Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierMultiplierCLM F
    (indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α))

lemma dyadicBoxProj_def {d : ℕ} (α : Fin d → ℤ × Bool) :
    dyadicBoxProj F α =
      Lp.fourierMultiplierCLM F
        (indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α)) := by
  simp [dyadicBoxProj]

private lemma dyadicPrefixProj_zero {d : ℕ} (α : Fin 0 → ℤ × Bool) :
    dyadicPrefixProj F (d := d) 0 (Nat.zero_le d) α = ContinuousLinearMap.id ℂ _ := by
  rw [dyadicPrefixProj]
  have hone : (indicatorSymbolLp (dyadicPrefixSet (d := d) 0 (Nat.zero_le d) α)
      (measurableSet_dyadicPrefixSet 0 (Nat.zero_le d) α) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_indicatorSymbolLp _ _] with ξ hξ
    rw [hξ, dyadicPrefixSet_zero, Set.indicator_univ]
  rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) hone, one_smul]

private lemma dyadicPrefixProj_snoc {d k : ℕ} (hk : k + 1 ≤ d) (α : Fin k → ℤ × Bool)
    (ι : ℤ × Bool) :
    dyadicPrefixProj F (d := d) (k + 1) hk (Fin.snoc α ι) =
      sharpDyadicCoord F ⟨k, hk⟩ ι ∘L dyadicPrefixProj F k (Nat.le_of_succ_le hk) α := by
  rw [dyadicPrefixProj, sharpDyadicCoord_def, dyadicPrefixProj,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_indicatorSymbolLp _ (measurableSet_dyadicPrefixSet (k + 1) hk _),
    Lp.coeFn_lpSMul (r := ∞)
      (indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin d) | ξ ⟨k, hk⟩ ∈ dyadicInterval1D ι}
        ((measurableSet_dyadicInterval1D ι).preimage
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨k, hk⟩).measurable))
      (indicatorSymbolLp (dyadicPrefixSet k (Nat.le_of_succ_le hk) α)
        (measurableSet_dyadicPrefixSet k (Nat.le_of_succ_le hk) α)),
    coeFn_indicatorSymbolLp
      {ξ : EuclideanSpace ℝ (Fin d) | ξ ⟨k, hk⟩ ∈ dyadicInterval1D ι}
      ((measurableSet_dyadicInterval1D ι).preimage
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨k, hk⟩).measurable),
    coeFn_indicatorSymbolLp _ (measurableSet_dyadicPrefixSet k (Nat.le_of_succ_le hk) α)]
    with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', h3, h4, smul_eq_mul, dyadicPrefixSet_snoc hk α ι]
  by_cases ha : ξ ∈ dyadicPrefixSet k (Nat.le_of_succ_le hk) α <;>
    by_cases hb : ξ ⟨k, hk⟩ ∈ dyadicInterval1D ι <;>
    simp [ha, hb]

private lemma dyadicPrefixProj_self {d : ℕ} (α : Fin d → ℤ × Bool) :
    dyadicPrefixProj F (d := d) d le_rfl α = dyadicBoxProj F α := by
  rw [dyadicPrefixProj, dyadicBoxProj]
  simp_rw [dyadicPrefixSet_self]

private def snocEquiv (k : ℕ) :
    (Fin k → ℤ × Bool) × (ℤ × Bool) ≃ (Fin (k + 1) → ℤ × Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun β := (Fin.init β, β (Fin.last k))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv β := Fin.snoc_init_self β

private lemma tsum_finset_sum_ennreal {α β : Type*} (s : Finset α) (f : α → β → ℝ≥0∞) :
    (∑' b : β, ∑ a ∈ s, f a b) = ∑ a ∈ s, ∑' b : β, f a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons, tsum_add, ih]

private theorem exists_eLpNorm_dyadicPrefix_le {d : ℕ} (k : ℕ) (hk : k ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (fun x ↦ (∑' α : Fin k → ℤ × Bool, ‖dyadicPrefixProj F k hk α f x‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm f p volume := by
  induction k with
  | zero =>
    refine ⟨1, fun f ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable f)]
    refine le_of_eq (eLpNorm_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only
    have hts : (∑' α : Fin 0 → ℤ × Bool, ‖dyadicPrefixProj F 0 hk α f x‖ₑ ^ 2) = ‖f x‖ₑ ^ 2 := by
      rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      simp [dyadicPrefixProj_zero]
    rw [hts, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  | succ k ih =>
    have hk' : k ≤ d := Nat.le_of_succ_le hk
    obtain ⟨C₁, hC₁⟩ := ih hk'
    let Hk := lp (fun _ : Fin k → ℤ × Bool ↦ F) 2
    obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_sharpDyadicCoord_le (F := Hk) (d := d) ⟨k, hk⟩ hp hp_top
    refine ⟨C₂ * C₁, fun f ↦ ?_⟩
    let G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun N x ↦
      (∑ α ∈ boxFinset k N,
        ∑' ι : ℤ × Bool, ‖dyadicPrefixProj F (k + 1) hk (Fin.snoc α ι) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
    have hG_meas : ∀ N, AEMeasurable (G N) volume := fun N ↦
      (Finset.aemeasurable_fun_sum _ fun α _ ↦
        AEMeasurable.tsum fun ι ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
    have hG_mono : ∀ x, Monotone (fun N ↦ G N x) := fun x N₁ N₂ hN ↦
      ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (boxFinset_mono hN)) (by norm_num)
    have hG_sup : ∀ x, (∑' β : Fin (k + 1) → ℤ × Bool,
        ‖dyadicPrefixProj F (k + 1) hk β f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) = ⨆ N, G N x := fun x ↦ by
      rw [← ENNReal.iSup_rpow_of_pos (by norm_num)]
      congr 1
      rw [← (snocEquiv k).tsum_eq, tsum_prod']
      simp only [snocEquiv]
      exact tsum_eq_iSup_boxFinset k fun α ↦
        ∑' ι : ℤ × Bool, ‖dyadicPrefixProj F (k + 1) hk (Fin.snoc α ι) f x‖ₑ ^ 2
    simp_rw [hG_sup]
    rw [eLpNorm_iSup_eq_iSup_eLpNorm hG_meas (.of_forall hG_mono)]
    refine iSup_le fun N ↦ ?_
    let emb : (Fin k → ℤ × Bool) → F →L[ℂ] Hk :=
      fun α ↦ lp.singleContinuousLinearMap ℂ (fun _ : Fin k → ℤ × Bool ↦ F) 2 α
    let gN : Lp Hk 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      ∑ α ∈ boxFinset k N, (emb α).compLpL 2 volume (dyadicPrefixProj F k hk' α f)
    have hsharp : ∀ ι : ℤ × Bool,
        sharpDyadicCoord Hk ⟨k, hk⟩ ι gN =
          ∑ α ∈ boxFinset k N, (emb α).compLpL 2 volume
            (dyadicPrefixProj F (k + 1) hk (Fin.snoc α ι) f) := fun ι ↦ by
      simp only [gN, map_sum, sharpDyadicCoord_def]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← compLpL_fourierMultiplierCLM, ← sharpDyadicCoord_def, dyadicPrefixProj_snoc hk α ι]
      rfl
    have hLHS_eq : eLpNorm (G N) p volume =
        eLpNorm (fun x ↦ (∑' ι : ℤ × Bool, ‖sharpDyadicCoord Hk ⟨k, hk⟩ ι gN x‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) p volume := by
      refine eLpNorm_congr_ae ?_
      have hae : ∀ᵐ x ∂volume, ∀ ι : ℤ × Bool,
          ‖sharpDyadicCoord Hk ⟨k, hk⟩ ι gN x‖ₑ ^ 2 =
            ∑ α ∈ boxFinset k N, ‖dyadicPrefixProj F (k + 1) hk (Fin.snoc α ι) f x‖ₑ ^ 2 := by
        rw [ae_all_iff]
        intro ι
        rw [hsharp ι]
        filter_upwards [Lp.coeFn_fun_finsetSum (boxFinset k N) fun α ↦
            (emb α).compLpL 2 volume (dyadicPrefixProj F (k + 1) hk (Fin.snoc α ι) f),
          ae_all_iff.2 fun α ↦ (emb α).coeFn_compLpL (p := 2) (μ := volume)
            (dyadicPrefixProj F (k + 1) hk (Fin.snoc α ι) f)] with x hx1 hx2
        rw [hx1]
        have hsum_eq : (∑ α ∈ boxFinset k N,
            ((emb α).compLpL 2 volume (dyadicPrefixProj F (k + 1) hk (Fin.snoc α ι) f) :
              EuclideanSpace ℝ (Fin d) → Hk) x) =
            ∑ α ∈ boxFinset k N, lp.single 2 α
              (dyadicPrefixProj F (k + 1) hk (Fin.snoc α ι) f x) :=
          Finset.sum_congr rfl fun α _ ↦ hx2 α
        rw [hsum_eq, lp.enorm_sum_single, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      filter_upwards [hae] with x hx
      dsimp only [G]
      congr 1
      rw [← tsum_finset_sum_ennreal]
      exact (tsum_congr hx).symm
    have hRHS_le : eLpNorm gN p volume ≤
        eLpNorm (fun x ↦ (∑' α : Fin k → ℤ × Bool, ‖dyadicPrefixProj F k hk' α f x‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) p volume := by
      refine eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable gN) ?_
      filter_upwards [Lp.coeFn_fun_finsetSum (boxFinset k N) fun α ↦
          (emb α).compLpL 2 volume (dyadicPrefixProj F k hk' α f),
        ae_all_iff.2 fun α ↦ (emb α).coeFn_compLpL (p := 2) (μ := volume)
          (dyadicPrefixProj F k hk' α f)] with x hx1 hx2
      rw [hx1, eNorm_eq_self]
      have hsum_eq : (∑ α ∈ boxFinset k N,
          ((emb α).compLpL 2 volume (dyadicPrefixProj F k hk' α f) :
            EuclideanSpace ℝ (Fin d) → Hk) x) =
          ∑ α ∈ boxFinset k N, lp.single 2 α (dyadicPrefixProj F k hk' α f x) :=
        Finset.sum_congr rfl fun α _ ↦ hx2 α
      rw [hsum_eq, lp.enorm_sum_single]
      exact ENNReal.rpow_le_rpow
        (sum_le_tsum (boxFinset k N)) (by norm_num)
    calc eLpNorm (G N) p volume
        = eLpNorm (fun x ↦ (∑' ι : ℤ × Bool, ‖sharpDyadicCoord Hk ⟨k, hk⟩ ι gN x‖ₑ ^ 2) ^
            (2⁻¹ : ℝ)) p volume := hLHS_eq
      _ ≤ C₂ * eLpNorm gN p volume := hC₂ gN
      _ ≤ C₂ * eLpNorm (fun x ↦ (∑' α : Fin k → ℤ × Bool,
            ‖dyadicPrefixProj F k hk' α f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by gcongr
      _ ≤ C₂ * (C₁ * eLpNorm f p volume) := by gcongr; exact hC₁ f
      _ = ↑(C₂ * C₁) * eLpNorm f p volume := by rw [ENNReal.coe_mul, mul_assoc]

/-- Forward $d$-dimensional sharp dyadic Littlewood–Paley square-function inequality for every
complex Hilbert space $F$ and $1 < p < \infty$. -/
theorem exists_eLpNorm_dyadicBox_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (fun x ↦ (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj F α f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_dyadicPrefix_le (F := F) (d := d) d le_rfl hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  simpa only [dyadicPrefixProj_self] using hC f

private lemma star_indicatorSymbolLp {E : Type*} [MeasureSpace E]
    (S : Set E) (hS : MeasurableSet S) :
    star (indicatorSymbolLp S hS) = indicatorSymbolLp S hS := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (indicatorSymbolLp S hS), coeFn_indicatorSymbolLp S hS]
    with ξ h1 h2
  rw [h1, Pi.star_apply, h2]
  by_cases h : ξ ∈ S <;> simp [h]

private lemma smul_self_indicatorSymbolLp {E : Type*} [MeasureSpace E]
    (S : Set E) (hS : MeasurableSet S) :
    (indicatorSymbolLp S hS • indicatorSymbolLp S hS : Lp ℂ ∞ (volume : Measure E)) =
      indicatorSymbolLp S hS := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (indicatorSymbolLp S hS) (indicatorSymbolLp S hS),
    coeFn_indicatorSymbolLp S hS] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  by_cases h : ξ ∈ S <;> simp [h]

private lemma inner_dyadicBoxProj_eq {d : ℕ} (α : Fin d → ℤ × Bool)
    (f g : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪dyadicBoxProj F α f, g⟫_ℂ = ⟪dyadicBoxProj F α f, dyadicBoxProj F α g⟫_ℂ := by
  have hidem : dyadicBoxProj F α (dyadicBoxProj F α f) = dyadicBoxProj F α f := by
    rw [dyadicBoxProj_def, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
      smul_self_indicatorSymbolLp]
  have hadj : ContinuousLinearMap.adjoint (dyadicBoxProj F α) = dyadicBoxProj F α := by
    rw [dyadicBoxProj_def, Lp.adjoint_fourierMultiplierCLM, star_indicatorSymbolLp]
  conv_lhs => rw [← hidem]
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

private lemma tendsto_sum_dyadicBoxProj {d : ℕ}
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun N : ℕ ↦ ∑ α ∈ boxFinset d N, dyadicBoxProj F α f) atTop (𝓝 f) := by
  let mN : ℕ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun N ↦ ∑ α ∈ boxFinset d N, indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α)
  have hmN_coe : ∀ N, (mN N : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∑ α ∈ boxFinset d N, (dyadicBox α).indicator (fun _ ↦ (1 : ℂ)) ξ := fun N ↦ by
    filter_upwards [Lp.coeFn_fun_finsetSum (boxFinset d N) fun α ↦
        indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α),
      ae_all_iff.2 fun α ↦ coeFn_indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α)]
      with ξ h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun α _ ↦ h2 α
  let oneSym : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    indicatorSymbolLp (Set.univ : Set (EuclideanSpace ℝ (Fin d))) MeasurableSet.univ
  have honeSym_coe : (oneSym : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_indicatorSymbolLp Set.univ MeasurableSet.univ] with ξ hξ
    rw [hξ, Set.indicator_univ]
  have h1 : Lp.fourierMultiplierCLM F oneSym f = f := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) honeSym_coe, one_smul,
      ContinuousLinearMap.id_apply]
  have h := Lp.tendsto_fourierMultiplierCLM_apply (F := F) (l := atTop) (C := 1)
    (m := mN) (m₀ := oneSym) (Eventually.of_forall fun N ↦ ?_) ?_ f
  · simpa only [mN, dyadicBoxProj_def, Lp.fourierMultiplierCLM_sum,
      FunLike.coe_sum, Finset.sum_apply, h1] using h
  · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [hmN_coe N] with ξ hξ
    rw [hξ]
    by_cases hmem : ∃ α ∈ boxFinset d N, ξ ∈ dyadicBox α
    · obtain ⟨α₀, hα₀, hξα₀⟩ := hmem
      have hsum : (∑ α ∈ boxFinset d N, (dyadicBox α).indicator (fun _ ↦ (1 : ℂ)) ξ) = 1 := by
        rw [Finset.sum_eq_single α₀]
        · exact Set.indicator_of_mem hξα₀ _
        · intro α _ hne
          exact Set.indicator_of_notMem
            (fun hξα ↦ Set.disjoint_left.1 (pairwiseDisjoint_dyadicBox hne) hξα hξα₀) _
        · intro hnot; exact absurd hα₀ hnot
      rw [hsum, norm_one]
    · push Not at hmem
      have hsum : (∑ α ∈ boxFinset d N, (dyadicBox α).indicator (fun _ ↦ (1 : ℂ)) ξ) = 0 :=
        Finset.sum_eq_zero fun α hα ↦ Set.indicator_of_notMem (hmem α hα) _
      rw [hsum, norm_zero]
      exact zero_le_one
  · have hae_nz : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume, ξ ∈ nonZeroCoordSet d := by
      rw [ae_iff]
      exact volume_compl_nonZeroCoordSet d
    filter_upwards [ae_all_iff.2 hmN_coe, honeSym_coe, hae_nz] with ξ h1 h2 hnz
    rw [h2]
    obtain ⟨α₀, hξα₀, huniq⟩ := exists_unique_mem_dyadicBox hnz
    obtain ⟨N₀, hN₀⟩ := exists_mem_boxFinset α₀
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
    rw [h1 N, Finset.sum_eq_single α₀]
    · exact Set.indicator_of_mem hξα₀ _
    · intro α _ hne
      exact Set.indicator_of_notMem (fun hξα ↦ hne (huniq α hξα)) _
    · intro hnot; exact absurd (boxFinset_mono hN hN₀) hnot

private lemma enorm_inner_le_lintegral_dyadicBox {d : ℕ}
    (f g : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖⟪f, g⟫_ℂ‖ₑ ≤
      ∫⁻ x, (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj F α f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
        (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj F α g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume := by
  refine le_of_tendsto' ((continuous_eNorm.tendsto _).comp
    ((tendsto_sum_dyadicBoxProj f).inner tendsto_const_nhds)) fun N ↦ ?_
  have hmeas : ∀ α : Fin d → ℤ × Bool,
      AEMeasurable (fun x ↦ ‖dyadicBoxProj F α f x‖ₑ * ‖dyadicBoxProj F α g x‖ₑ) volume :=
    fun α ↦ (Lp.aestronglyMeasurable _).eNorm.mul (Lp.aestronglyMeasurable _).eNorm
  calc ‖⟪∑ α ∈ boxFinset d N, dyadicBoxProj F α f, g⟫_ℂ‖ₑ
      = ‖∑ α ∈ boxFinset d N, ∫ x, ⟪dyadicBoxProj F α f x, dyadicBoxProj F α g x⟫_ℂ ∂volume‖ₑ := by
        rw [sum_inner]
        refine congrArg _ (Finset.sum_congr rfl fun α _ ↦ ?_)
        rw [inner_dyadicBoxProj_eq, L2.inner_def]
    _ ≤ ∑ α ∈ boxFinset d N, ∫⁻ x, ‖dyadicBoxProj F α f x‖ₑ * ‖dyadicBoxProj F α g x‖ₑ ∂volume :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦
          (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _))
    _ = ∫⁻ x, ∑ α ∈ boxFinset d N, ‖dyadicBoxProj F α f x‖ₑ * ‖dyadicBoxProj F α g x‖ₑ ∂volume :=
        (lintegral_finsetSum' _ fun α _ ↦ hmeas α).symm
    _ ≤ ∫⁻ x, (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj F α f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
          (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj F α g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume := by
        refine lintegral_mono fun x ↦ ?_
        have hcs := ENNReal.inner_le_Lp_mul_Lq (boxFinset d N)
          (fun α ↦ ‖dyadicBoxProj F α f x‖ₑ) (fun α ↦ ‖dyadicBoxProj F α g x‖ₑ)
          Real.HolderConjugate.two_two
        simp only [one_div, ENNReal.rpow_two] at hcs
        refine hcs.trans (mul_le_mul' ?_ ?_) <;>
          exact ENNReal.rpow_le_rpow (sum_le_tsum (boxFinset d N)) (by norm_num)

/-- Reverse $d$-dimensional sharp dyadic Littlewood–Paley square-function inequality for every
complex Hilbert space $F$ and $1 < p < \infty$. -/
theorem exists_eLpNorm_le_dyadicBox {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm f p volume ≤
        C * eLpNorm (fun x ↦ (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj F α f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          p volume := by
  set P := p.toReal
  have hP : 1 < P := by simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp_top).2 hp
  set q := ENNReal.ofReal (P / (P - 1))
  have hq : 1 < q := ENNReal.one_lt_ofReal.2 (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hpq : p.HolderConjugate q := by
    refine ENNReal.HolderConjugate.of_toReal ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
    exact Real.HolderConjugate.conjExponent hP
  obtain ⟨C, hC⟩ := exists_eLpNorm_dyadicBox_le (F := F) (d := d) hq ENNReal.ofReal_ne_top
  refine ⟨C, fun f ↦ ?_⟩
  set S : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun h x ↦
    (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj F α h x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hS : ∀ h, AEMeasurable (S h) volume := fun h ↦
    (AEMeasurable.tsum fun α ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  refine (Lp.aestronglyMeasurable f).eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ)
    (q' := q) fun g s hs hgs hg ↦ ?_
  have hg2 : MemLp g 2 volume := hg.mono_exponent_of_measure_support_ne_top hgs hs le_top
  set G := hg2.toLp g
  have hGg : (G : EuclideanSpace ℝ (Fin d) → F) =ᵐ[volume] g := hg2.coeFn_toLp
  have hpair : ∫ x, ⟪f x, g x⟫_ℂ ∂volume = ⟪f, G⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hGg.mono fun x hx ↦ by simp only [hx])
  have hHolder : ∫⁻ x, S f x * S G x ∂volume ≤ eLpNorm (S f) p volume * eLpNorm (S G) q volume := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (μ := volume) (p := p) (q := q)
      (r := 1) (fun a b : ℝ≥0∞ ↦ a * b) 1 (f := S f) (g := S G)
      (fun _ _ ↦ ((hS f).mul (hS G)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp) zero_lt_one
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ S f x * S G x)
      ((hS f).mul (hS G)).aestronglyMeasurable] at h
    simpa only [eNorm_eq_self, one_mul] using h
  have hSG : eLpNorm (S G) q volume ≤ C * eLpNorm g q volume := by
    rw [← eLpNorm_congr_ae hGg]
    exact hC G
  rw [hpair]
  calc ‖⟪f, G⟫_ℂ‖ₑ
      ≤ ∫⁻ x, S f x * S G x ∂volume := enorm_inner_le_lintegral_dyadicBox f G
    _ ≤ eLpNorm (S f) p volume * (C * eLpNorm g q volume) := hHolder.trans (by gcongr)
    _ = ↑C * eLpNorm (S f) p volume * eLpNorm g q volume := by ring

end SharpDyadicPaley

end TauCeti.PDE
