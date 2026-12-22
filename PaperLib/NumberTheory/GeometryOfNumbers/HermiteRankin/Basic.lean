module

public import PaperLib.NumberTheory.GeometryOfNumbers.HermiteRankin.Defs
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Rankin Invariants, Duality, and Maximal Final Gram–Schmidt Vectors

This module develops Rankin's higher-rank lattice invariants $\gamma_{D, r}(L)$ and constants
$\gamma_{D, r}$ on top of `HermiteRankin.Defs`, lattice duality, and adapted-basis machinery:

* The Rankin invariant `ZLattice.rankinInvariant` and dimension-$D$ Rankin constant
  `ZLattice.latticeRankinConstant`.
* Attainment of `ZLattice.rankinInvariant` on an initial prefix of a `ℤ`-basis of `L`
  (`ZLattice.exists_basis_sublatticeVolume_eq_rankinInvariant`) via Minkowski's second theorem
  and the adapted-basis theorem.
* Uniform Minkowski upper bound `ZLattice.rankinInvariant_le_finrank_pow`, strict positivity, and
  exact specializations at $r = 0$, $r = 1$ (`hermiteInvariant`), and $r = D$.
* Block-determinant identity for complementary sublattice volumes of dual bases
  (`ZLattice.sublatticeVolume_dual_complement`), yielding Rankin duality
  $\gamma_{D, D-r}(L^*) = \gamma_{D, r}(L)$ and $\gamma_{D, D-r} = \gamma_{D, r}$.
* Application to the final Gram–Schmidt vector (`ZLattice.exists_basis_gramSchmidt_last_ge`).

## Main declarations

* `ZLattice.rankinInvariant`, `ZLattice.rankinInvariant_def`, `ZLattice.rankinInvariant_comap`,
  `ZLattice.rankinInvariant_zero`, `ZLattice.rankinInvariant_one`, `ZLattice.rankinInvariant_self`.
* `ZLattice.exists_basis_sublatticeVolume_eq_rankinInvariant`, `ZLattice.rankinInvariant_pos`,
  `ZLattice.rankinInvariant_le_finrank_pow`.
* `ZLattice.sublatticeVolume_dual_complement`, `ZLattice.rankinInvariant_dual`.
* `ZLattice.latticeRankinConstant`, `ZLattice.latticeRankinConstant_def`,
  `ZLattice.rankinInvariant_le_latticeRankinConstant`, `ZLattice.latticeRankinConstant_pos`,
  `ZLattice.latticeRankinConstant_one`, `ZLattice.latticeRankinConstant_duality`.
* `ZLattice.rankinInvariant_sub_one_le_latticeHermite`,
  `ZLattice.exists_basis_gramSchmidt_last_ge`.

## References

* François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, Gilles Zémor, *A
  Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions*, arXiv:2502.04995 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace BigOperators Pointwise

namespace ZLattice

section VolumeHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sublatticeVolume_le_prod_norm {r : ℕ} (x : Fin r → E) :
    sublatticeVolume x ≤ ∏ i : Fin r, ‖x i‖ := by
  rw [sublatticeVolume_def]
  have hdet : (Matrix.gram ℝ x).det ≤ ∏ i : Fin r, ‖x i‖ ^ 2 :=
    Matrix.det_gram_le_prod_norm_sq x
  rw [Finset.prod_pow] at hdet
  exact (Real.sqrt_le_sqrt hdet).trans_eq
    (Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

private lemma sublatticeVolume_map_isometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {r : ℕ} (e : F ≃ₗᵢ[ℝ] E) (x : Fin r → F) :
    sublatticeVolume (fun i ↦ e (x i)) = sublatticeVolume x := by
  have hgram : (Matrix.gram ℝ fun i ↦ e (x i)) = Matrix.gram ℝ x := by
    ext i j
    simp [Matrix.gram_apply]
  rw [sublatticeVolume_def, sublatticeVolume_def, hgram]

private lemma linearIndependent_fin_snoc {k : ℕ} {x : Fin k → E} {v : E}
    (hx : LinearIndependent ℝ x) (hv : v ∉ Submodule.span ℝ (Set.range x)) :
    LinearIndependent ℝ (Fin.snoc (α := fun _ ↦ E) x v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hg_last : g (Fin.last k) = 0 := by
    by_contra h0
    have hv_mem : v ∈ Submodule.span ℝ (Set.range x) := by
      have hsmul : g (Fin.last k) • v = -∑ i : Fin k, g i.castSucc • x i :=
        eq_neg_of_add_eq_zero_right hg
      have hinv : v = (-(g (Fin.last k))⁻¹) • ∑ i : Fin k, g i.castSucc • x i := by
        calc v = (g (Fin.last k))⁻¹ • (g (Fin.last k) • v) := by
              rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (g (Fin.last k))⁻¹ • (-∑ i : Fin k, g i.castSucc • x i) := by rw [hsmul]
          _ = (-(g (Fin.last k))⁻¹) • ∑ i : Fin k, g i.castSucc • x i := by simp
      rw [hinv]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    exact hv hv_mem
  rw [hg_last, zero_smul, add_zero] at hg
  have hcast := Fintype.linearIndependent_iff.mp hx (fun i ↦ g i.castSucc) hg
  intro i
  induction i using Fin.lastCases with
  | last => exact hg_last
  | cast j => exact hcast j

end VolumeHelpers

section RankinInvariant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The $r$-th Rankin invariant of a full lattice `L` in a $D$-dimensional real inner product
space:
$\gamma_{D,r}(L) = \inf \{ (\mathrm{vol}(x_0, \dots, x_{r-1}) / \mathrm{covol}(L)^{r/D})^2
  \mid x_i \in L \text{ linearly independent over } \mathbb{R} \}$. -/
def rankinInvariant (L : Submodule ℤ E) (r : ℕ) : ℝ :=
  sInf {(sublatticeVolume x / (covolume L volume) ^ ((r : ℝ) / Module.finrank ℝ E)) ^ 2 |
    (x : Fin r → E) (_ : ∀ i, x i ∈ L) (_ : LinearIndependent ℝ x)}

theorem rankinInvariant_def (L : Submodule ℤ E) (r : ℕ) :
    rankinInvariant L r =
      sInf {(sublatticeVolume x / (covolume L volume) ^ ((r : ℝ) / Module.finrank ℝ E)) ^ 2 |
        (x : Fin r → E) (_ : ∀ i, x i ∈ L) (_ : LinearIndependent ℝ x)} := (rfl)

private lemma covolume_comap_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (e : F ≃ₗᵢ[ℝ] E) :
    covolume (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) volume = covolume L volume := by
  let b := Free.chooseBasis ℤ L
  let b' := b.ofZLatticeComap ℝ L e.toLinearEquiv
  have hsq1 := covolume_sq_eq_det_gram (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) b'
  have hsq2 := covolume_sq_eq_det_gram L b
  have hgram : (Matrix.gram ℝ fun i ↦ (b' i : F)) = Matrix.gram ℝ fun i ↦ (b i : E) := by
    ext i j
    simp [Matrix.gram_apply, b', Basis.ofZLatticeComap]
  have hpow : covolume (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) volume ^ 2 =
      covolume L volume ^ 2 := by
    rw [hsq1, hgram, ← hsq2]
  exact (pow_left_inj₀ (covolume_pos _ volume).le (covolume_pos _ volume).le
    two_ne_zero).mp hpow

/-- Pullback along a linear isometry equivalence preserves the Rankin invariant. -/
theorem rankinInvariant_comap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (e : F ≃ₗᵢ[ℝ] E) (r : ℕ) :
    rankinInvariant (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) r = rankinInvariant L r := by
  have hcov := covolume_comap_eq L e
  have hfr : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq
  rw [rankinInvariant_def, rankinInvariant_def, hcov, hfr]
  congr 1
  ext t
  constructor
  · rintro ⟨y, hy, hli, rfl⟩
    refine ⟨fun i ↦ e (y i), hy, ?_, ?_⟩
    · exact hli.map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    · rw [sublatticeVolume_map_isometry]
  · rintro ⟨x, hx, hli, rfl⟩
    refine ⟨fun i ↦ e.symm (x i), by simp [hx], ?_, ?_⟩
    · exact hli.map' e.symm.toLinearEquiv.toLinearMap
        (LinearMap.ker_eq_bot.mpr e.symm.injective)
    · have heq : (fun i ↦ e (e.symm (x i))) = x := by ext i; simp
      rw [← sublatticeVolume_map_isometry e (fun i ↦ e.symm (x i)), heq]

/-- The $0$-th Rankin invariant of every lattice equals `1`. -/
@[simp]
theorem rankinInvariant_zero (L : Submodule ℤ E) : rankinInvariant L 0 = 1 := by
  rw [rankinInvariant_def]
  have hset :
      {(sublatticeVolume x / (covolume L volume) ^ (((0 : ℕ) : ℝ) / Module.finrank ℝ E)) ^ 2 |
        (x : Fin 0 → E) (_ : ∀ i, x i ∈ L) (_ : LinearIndependent ℝ x)} = {1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, zero_div,
      Real.rpow_zero, div_one]
    constructor
    · rintro ⟨x, -, -, rfl⟩
      simp [sublatticeVolume_def, Matrix.det_isEmpty]
    · rintro rfl
      refine ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, ?_⟩
      simp [sublatticeVolume_def, Matrix.det_isEmpty]
  rw [hset, csInf_singleton]

/-- The $1$-st Rankin invariant coincides with the Hermite invariant. -/
theorem rankinInvariant_one (L : Submodule ℤ E) : rankinInvariant L 1 = hermiteInvariant L := by
  rw [rankinInvariant_def, hermiteInvariant_def]
  congr 1
  ext t
  constructor
  · rintro ⟨x, hxL, hxli, rfl⟩
    refine ⟨x 0, hxL 0, hxli.ne_zero 0, ?_⟩
    have hvol : sublatticeVolume x = ‖x 0‖ := by
      rw [sublatticeVolume_def]
      have hdet : (Matrix.gram ℝ x).det = ‖x 0‖ ^ 2 := by
        rw [Matrix.det_unique]
        simp [Matrix.gram_apply]
      rw [hdet, Real.sqrt_sq (norm_nonneg _)]
    simp [hvol]
  · rintro ⟨v, hvL, hv0, rfl⟩
    have hvli : LinearIndependent ℝ (fun _ : Fin 1 ↦ v) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      exact (smul_eq_zero.mp (by simpa using hg)).resolve_right hv0
    refine ⟨fun _ ↦ v, fun _ ↦ hvL, hvli, ?_⟩
    have hvol : sublatticeVolume (fun _ : Fin 1 ↦ v) = ‖v‖ := by
      rw [sublatticeVolume_def]
      have hdet : (Matrix.gram ℝ fun _ : Fin 1 ↦ v).det = ‖v‖ ^ 2 := by
        rw [Matrix.det_unique]
        simp [Matrix.gram_apply]
      rw [hdet, Real.sqrt_sq (norm_nonneg _)]
    simp [hvol]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_extend_linearIndependent_mem (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∀ m k : ℕ, ∀ hk : k + m = Module.finrank ℝ E, ∀ y : Fin k → E,
      (∀ i, y i ∈ L) → LinearIndependent ℝ y →
        ∃ e : Fin (Module.finrank ℝ E) → E,
          (∀ i, e i ∈ L) ∧ LinearIndependent ℝ e ∧
            ∀ i : Fin k, e (Fin.castLE (by omega) i) = y i := by
  intro m
  induction m with
  | zero =>
    intro k hk y hyL hyli
    have hkeq : k = Module.finrank ℝ E := by omega
    subst hkeq
    exact ⟨y, hyL, hyli, fun i ↦ rfl⟩
  | succ m ih =>
    intro k hk y hyL hyli
    have hlt : k < Module.finrank ℝ E := by omega
    have hne_top : Submodule.span ℝ (Set.range y) ≠ ⊤ := by
      intro htop
      have hfr := finrank_span_eq_card hyli
      rw [htop, finrank_top, Fintype.card_fin] at hfr
      omega
    have hnot_sub : ¬ (L : Set E) ⊆ Submodule.span ℝ (Set.range y) := by
      intro hsub
      have htop : Submodule.span ℝ (L : Set E) = ⊤ := IsZLattice.span_top
      have hle : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ (Set.range y) := by
        rw [← htop]
        exact Submodule.span_le.mpr hsub
      exact hne_top (top_le_iff.mp hle)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨w, hwL, hw_not⟩ := hnot_sub
    have hsnoc_li : LinearIndependent ℝ (Fin.snoc (α := fun _ ↦ E) y w) :=
      linearIndependent_fin_snoc hyli hw_not
    have hsnoc_L : ∀ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ E) y w i ∈ L := by
      intro i
      induction i using Fin.lastCases with
      | last => simpa using hwL
      | cast j => simpa using hyL j
    obtain ⟨e, heL, heli, heext⟩ :=
      ih (k + 1) (by omega) (Fin.snoc (α := fun _ ↦ E) y w) hsnoc_L hsnoc_li
    refine ⟨e, heL, heli, fun i ↦ ?_⟩
    have h1 := heext i.castSucc
    simp only [Fin.snoc_castSucc] at h1
    exact h1

private lemma exists_basis_sublatticeVolume_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {r : ℕ} (hr : r ≤ Module.finrank ℝ E) (x : Fin r → E)
    (hxL : ∀ i, x i ∈ L) (hxli : LinearIndependent ℝ x) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      sublatticeVolume (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) ≤ sublatticeVolume x := by
  set D : ℕ := Module.finrank ℝ E
  obtain ⟨e, heL, heli, he_ext⟩ :=
    exists_extend_linearIndependent_mem L (D - r) r (by omega) x hxL hxli
  have he_top : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ (Set.range e) := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = D := by
      rw [finrank_span_eq_card heli, Fintype.card_fin]
    have htop : Submodule.span ℝ (Set.range e) = ⊤ := Submodule.eq_top_of_finrank_eq hfin
    exact htop.ge
  let eBasis : Module.Basis (Fin D) ℝ E := Module.Basis.mk heli he_top
  have heBasis_apply : ∀ i : Fin D, eBasis i = e i := fun i ↦ by
    simp [eBasis]
  have heBasis_L : ∀ i : Fin D, eBasis i ∈ L := fun i ↦ by
    rw [heBasis_apply]; exact heL i
  obtain ⟨b, hb_flag⟩ := ZLattice.exists_basis_span_image_eq_flag eBasis heBasis_L
  refine ⟨b, ?_⟩
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  have hWfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let xW : Fin r → W := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hxW_li : LinearIndependent ℝ xW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    exact Fintype.linearIndependent_iff.mp hxli c (by simpa [xW] using congrArg Subtype.val hc)
  have hxW_top : Submodule.span ℝ (Set.range xW) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    congr 1
    ext y
    simp [xW]
  let bxW : Module.Basis (Fin r) ℝ W := Module.Basis.mk hxW_li hxW_top.ge
  let k : Fin (D + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hk_eq : eBasis.flag k = W := by
    rw [Basis.flag]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, k]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjr : j.val < r := by
        simpa [Fin.lt_def] using hj
      refine ⟨⟨j.val, hjr⟩, ?_⟩
      rw [← he_ext ⟨j.val, hjr⟩, ← heBasis_apply]
      rfl
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.castLE hr i, by simp [Fin.lt_def], ?_⟩
      rw [heBasis_apply, he_ext]
  have hflag_k : Submodule.span ℝ (Set.range fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) = W := by
    have hfb := hb_flag k
    rw [hk_eq] at hfb
    rw [← hfb]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, k]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castLE hr i, by simp [Fin.lt_def], rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hjr : j.val < r := by simpa [Fin.lt_def] using hj
      exact ⟨⟨j.val, hjr⟩, rfl⟩
  have hbW_mem : ∀ i : Fin r, (b (Fin.castLE hr i) : E) ∈ W := fun i ↦ by
    rw [← hflag_k]
    exact Submodule.subset_span ⟨i, rfl⟩
  let bW : Fin r → W := fun i ↦ ⟨(b (Fin.castLE hr i) : E), hbW_mem i⟩
  have hbW_li : LinearIndependent ℝ bW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ i : Fin r, (c i) • (b (Fin.castLE hr i) : E) = 0 := by
      simpa [bW] using congrArg Subtype.val hc
    have hsum' : ∑ i : Fin r, (c i) • (b.ofZLatticeBasis ℝ L (Fin.castLE hr i)) = 0 := by
      simpa [Basis.ofZLatticeBasis_apply] using hsum
    have hli_b := (b.ofZLatticeBasis ℝ L).linearIndependent.comp (Fin.castLE hr)
      (fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
    exact Fintype.linearIndependent_iff.mp hli_b c hsum'
  have hbW_top : Submodule.span ℝ (Set.range bW) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    convert hflag_k using 2
    ext z
    simp [bW]
  let bbW : Module.Basis (Fin r) ℝ W := Module.Basis.mk hbW_li hbW_top.ge
  let Sx : Submodule ℤ W := Submodule.span ℤ (Set.range bxW)
  let Sb : Submodule ℤ W := Submodule.span ℤ (Set.range bbW)
  have hSx_le_Sb : Sx ≤ Sb := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hxi_repr : ∀ j : Fin D, r ≤ j.val →
        (b.ofZLatticeBasis ℝ L).equivFun (x i) j = 0 := by
      intro j hj
      refine equivFun_ofZLatticeBasis_apply_eq_zero hb_flag j ?_
      rw [← he_ext i, ← heBasis_apply]
      exact Submodule.subset_span ⟨Fin.castLE hr i, by
        simp only [Set.mem_Iio, Fin.lt_def, Fin.val_castLE]
        exact lt_of_lt_of_le i.isLt hj, rfl⟩
    have hxi_eq : x i = ∑ j : Fin r,
        ((b.repr ⟨x i, hxL i⟩ (Fin.castLE hr j) : ℤ) : ℝ) •
          (b (Fin.castLE hr j) : E) := by
      have hfull : x i = ∑ j : Fin D,
          (b.ofZLatticeBasis ℝ L).equivFun (x i) j • (b.ofZLatticeBasis ℝ L j) :=
        ((b.ofZLatticeBasis ℝ L).sum_equivFun (x i)).symm
      have hsplit : ∀ j : Fin D,
          (b.ofZLatticeBasis ℝ L).equivFun (x i) j • (b.ofZLatticeBasis ℝ L j) =
            if j.val < r then
              ((b.repr ⟨x i, hxL i⟩ j : ℤ) : ℝ) • (b j : E)
            else 0 := by
        intro j
        split_ifs with hj
        · congr 1
          · exact b.ofZLatticeBasis_repr_apply ℝ L ⟨x i, hxL i⟩ j
          · exact b.ofZLatticeBasis_apply ℝ L j
        · rw [hxi_repr j (Nat.le_of_not_lt hj), zero_smul]
      calc x i = ∑ j : Fin D,
            (b.ofZLatticeBasis ℝ L).equivFun (x i) j • (b.ofZLatticeBasis ℝ L j) := hfull
        _ = ∑ j : Fin D,
            (if j.val < r then ((b.repr ⟨x i, hxL i⟩ j : ℤ) : ℝ) • (b j : E) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hsplit j
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < r),
            ((b.repr ⟨x i, hxL i⟩ j : ℤ) : ℝ) • (b j : E) :=
          (Finset.sum_filter _ _).symm
        _ = ∑ j : Fin r,
            ((b.repr ⟨x i, hxL i⟩ (Fin.castLE hr j) : ℤ) : ℝ) •
              (b (Fin.castLE hr j) : E) := by
          have hinj : Function.Injective (Fin.castLE hr) := fun a₁ a₂ h ↦
            Fin.ext (by simpa using congrArg Fin.val h)
          have hfilter : Finset.univ.filter (fun j : Fin D ↦ j.val < r) =
              Finset.univ.map ⟨Fin.castLE hr, hinj⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            exact ⟨fun h ↦ ⟨⟨j.val, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
          rw [hfilter, Finset.sum_map]
          simp only [Function.Embedding.coeFn_mk]
    have hz_smul : ∀ (c : ℤ) (v : E), c • v = (c : ℝ) • v := fun c v ↦ by
      calc c • v = c • ((1 : ℝ) • v) := by rw [one_smul]
        _ = (c • (1 : ℝ)) • v := (smul_assoc c (1 : ℝ) v).symm
        _ = (c : ℝ) • v := by simp
    have hcoe_zsmul : ∀ (c : ℤ) (w : W), ((c • w : W) : E) = c • (w : E) :=
      fun c w ↦ map_zsmul W.subtype c w
    have hbxW_eq : (bxW i : W) = ∑ j : Fin r,
        (b.repr ⟨x i, hxL i⟩ (Fin.castLE hr j)) • bbW j := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp_rw [hcoe_zsmul]
      simp only [bxW, bbW, Basis.coe_mk, xW, bW]
      change x i = ∑ j : Fin r,
        (b.repr ⟨x i, hxL i⟩ (Fin.castLE hr j)) • (b (Fin.castLE hr j) : E)
      conv_lhs => rw [hxi_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (hz_smul _ _).symm
    change bxW i ∈ Sb
    rw [hbxW_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem Sb _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcov_le : covolume Sb volume ≤ covolume Sx volume :=
    covolume_le_covolume_of_le hSx_le_Sb volume
  have hcov_Sb : covolume Sb volume =
      sublatticeVolume (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) := by
    have hsq := covolume_span_sq_eq_det_gram bbW
    have hgram : Matrix.gram ℝ (⇑bbW) =
        Matrix.gram ℝ (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) := by
      ext i j
      simp [Matrix.gram_apply, bbW, bW]
    rw [hgram, ← sublatticeVolume_sq] at hsq
    exact (pow_left_inj₀ (covolume_pos Sb volume).le (sublatticeVolume_nonneg _)
      two_ne_zero).mp hsq
  have hcov_Sx : covolume Sx volume = sublatticeVolume x := by
    have hsq := covolume_span_sq_eq_det_gram bxW
    have hgram : Matrix.gram ℝ (⇑bxW) = Matrix.gram ℝ x := by
      ext i j
      simp [Matrix.gram_apply, bxW, xW]
    rw [hgram, ← sublatticeVolume_sq] at hsq
    exact (pow_left_inj₀ (covolume_pos Sx volume).le (sublatticeVolume_nonneg _)
      two_ne_zero).mp hsq
  rwa [hcov_Sb, hcov_Sx] at hcov_le

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_min_norm_of_pos_finrank (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hD : 0 < Module.finrank ℝ E) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ v ∈ L, v ≠ 0 → lam0 ≤ ‖v‖ := by
  have hL : L ≠ ⊥ := by
    intro hbot
    have htop : Submodule.span ℝ (L : Set E) = ⊤ := IsZLattice.span_top
    have hspan : (⊤ : Submodule ℝ E) = ⊥ := by rw [← htop, hbot]; simp
    have hfr := congrArg (fun M : Submodule ℝ E ↦ Module.finrank ℝ M) hspan
    simp at hfr
    omega
  obtain ⟨v₀, hv₀L, hv₀0, hmin⟩ := Submodule.exists_norm_le_of_ne_bot L hL
  exact ⟨‖v₀‖, norm_pos_iff.mpr hv₀0, hmin⟩

omit [FiniteDimensional ℝ E] in
private lemma sublatticeVolume_eq_of_span_eq {r : ℕ} {x x' : Fin r → E}
    (hxli : LinearIndependent ℝ x) (hx'li : LinearIndependent ℝ x')
    (hspan : Submodule.span ℤ (Set.range x) = Submodule.span ℤ (Set.range x')) :
    sublatticeVolume x = sublatticeVolume x' := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  have hWfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have hW_eq : Submodule.span ℝ (Set.range x') = W := by
    have h1 : Submodule.span ℝ (Set.range x) =
        Submodule.span ℝ ((Submodule.span ℤ (Set.range x) : Set E)) := by
      apply le_antisymm
      · exact Submodule.span_mono Submodule.subset_span
      · rw [Submodule.span_le]
        intro z hz
        exact Submodule.span_subset_span ℤ ℝ _ hz
    have h2 : Submodule.span ℝ (Set.range x') =
        Submodule.span ℝ ((Submodule.span ℤ (Set.range x') : Set E)) := by
      apply le_antisymm
      · exact Submodule.span_mono Submodule.subset_span
      · rw [Submodule.span_le]
        intro z hz
        exact Submodule.span_subset_span ℤ ℝ _ hz
    rw [h2, ← hspan, ← h1]
  have hx'W : ∀ i, x' i ∈ W := fun i ↦ by rw [← hW_eq]; exact Submodule.subset_span ⟨i, rfl⟩
  let xW : Fin r → W := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  let x'W : Fin r → W := fun i ↦ ⟨x' i, hx'W i⟩
  have hxW_li : LinearIndependent ℝ xW := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    exact Fintype.linearIndependent_iff.mp hxli c (by simpa [xW] using congrArg Subtype.val hc)
  have hx'W_li : LinearIndependent ℝ x'W := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    exact Fintype.linearIndependent_iff.mp hx'li c (by simpa [x'W] using congrArg Subtype.val hc)
  have hxW_top : Submodule.span ℝ (Set.range xW) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    congr 1; ext z; simp [xW]
  have hx'W_top : Submodule.span ℝ (Set.range x'W) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    convert hW_eq using 2; ext z; simp [x'W]
  let bx : Module.Basis (Fin r) ℝ W := Module.Basis.mk hxW_li hxW_top.ge
  let bx' : Module.Basis (Fin r) ℝ W := Module.Basis.mk hx'W_li hx'W_top.ge
  have hS_eq : Submodule.span ℤ (Set.range bx) = Submodule.span ℤ (Set.range bx') := by
    apply Submodule.map_injective_of_injective
      (f := W.subtype.restrictScalars ℤ) Subtype.val_injective
    rw [Submodule.map_span, Submodule.map_span]
    have hs1 : (W.subtype.restrictScalars ℤ) '' Set.range bx = Set.range x := by
      ext z; simp [bx, xW]
    have hs2 : (W.subtype.restrictScalars ℤ) '' Set.range bx' = Set.range x' := by
      ext z; simp [bx', x'W]
    rw [hs1, hs2, hspan]
  have h1 := covolume_span_sq_eq_det_gram bx
  have h2 := covolume_span_sq_eq_det_gram bx'
  rw [hS_eq] at h1
  have hgram1 : Matrix.gram ℝ (⇑bx) = Matrix.gram ℝ x := by
    ext i j; simp [Matrix.gram_apply, bx, xW]
  have hgram2 : Matrix.gram ℝ (⇑bx') = Matrix.gram ℝ x' := by
    ext i j; simp [Matrix.gram_apply, bx', x'W]
  rw [hgram1, ← sublatticeVolume_sq] at h1
  rw [hgram2, ← sublatticeVolume_sq] at h2
  have hsq : sublatticeVolume x ^ 2 = sublatticeVolume x' ^ 2 := h1.symm.trans h2
  exact (pow_left_inj₀ (sublatticeVolume_nonneg _) (sublatticeVolume_nonneg _)
    two_ne_zero).mp hsq

private lemma exists_min_sublatticeVolume_of_pos (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {r : ℕ} (hr0 : 0 < r) (hrD : r ≤ Module.finrank ℝ E) :
    ∃ x₀ : Fin r → E, (∀ i, x₀ i ∈ L) ∧ LinearIndependent ℝ x₀ ∧
      ∀ x : Fin r → E, (∀ i, x i ∈ L) → LinearIndependent ℝ x →
        sublatticeVolume x₀ ≤ sublatticeVolume x := by
  classical
  have hD : 0 < Module.finrank ℝ E := lt_of_lt_of_le hr0 hrD
  let b_init := Free.chooseBasis ℤ L
  have hcard_init : Module.finrank ℝ E = Fintype.card (Free.ChooseBasisIndex ℤ L) := by
    rw [← ZLattice.rank ℝ L, finrank_eq_card_basis b_init]
  let e_init : Fin (Module.finrank ℝ E) ≃ Free.ChooseBasisIndex ℤ L :=
    (Fintype.equivFinOfCardEq hcard_init.symm).symm
  let x_init : Fin r → E := fun i ↦ (b_init (e_init (Fin.castLE hrD i)) : E)
  have hx_init_L : ∀ i, x_init i ∈ L := fun i ↦ (b_init _).property
  have hx_init_li : LinearIndependent ℝ x_init := by
    have hb_li := (b_init.ofZLatticeBasis ℝ L).linearIndependent
    have hinj : Function.Injective (fun i : Fin r ↦ e_init (Fin.castLE hrD i)) :=
      e_init.injective.comp (fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    have hcomp : (⇑(b_init.ofZLatticeBasis ℝ L) ∘ fun i : Fin r ↦ e_init (Fin.castLE hrD i)) =
        x_init := funext fun i ↦ b_init.ofZLatticeBasis_apply ℝ L _
    rw [← hcomp]
    exact hb_li.comp _ hinj
  set M : ℝ := sublatticeVolume x_init
  obtain ⟨lam0, hlam0, hlam0_min⟩ := exists_min_norm_of_pos_finrank L hD
  set V_r : ℝ := volume.real (ConvexBody.euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r)))
  have hV_r : 0 < V_r := ConvexBody.volume_real_euclideanUnitBall_pos r
  set R₀ : ℝ := (2 : ℝ) ^ r * M / (V_r * lam0 ^ (r - 1)) + 1
  have hM_pos : 0 < M := (sublatticeVolume_pos_iff x_init).mpr hx_init_li
  have hR₀_pos : 0 < R₀ := by positivity
  let K : Set E := (L : Set E) ∩ Metric.closedBall 0 ((r : ℝ) * R₀)
  have hK_fin : K.Finite := by
    change ((L : Set E) ∩ Metric.closedBall 0 ((r : ℝ) * R₀)).Finite
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup Metric.isBounded_closedBall
  have hspan_mem_K : ∀ x : Fin r → E, (∀ i, x i ∈ L) → LinearIndependent ℝ x →
      sublatticeVolume x ≤ M →
        Submodule.span ℤ (Set.range x) =
          Submodule.span ℤ ((Submodule.span ℤ (Set.range x) : Set E) ∩ K) := by
    intro x hxL hxli hxM
    refine le_antisymm ?_ (Submodule.span_le.mpr Set.inter_subset_left)
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range x)
    have hWfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    let xW : Fin r → W := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hxW_li : LinearIndependent ℝ xW := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      exact Fintype.linearIndependent_iff.mp hxli c (by simpa [xW] using congrArg Subtype.val hc)
    have hxW_top : Submodule.span ℝ (Set.range xW) = ⊤ := by
      apply Submodule.map_injective_of_injective W.injective_subtype
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
      congr 1; ext z; simp [xW]
    have hW_dim : Module.finrank ℝ W = r := by
      have h := finrank_span_eq_card hxW_li
      rwa [hxW_top, finrank_top, Fintype.card_fin] at h
    let oW := (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
    let isoW : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := oW.repr
    let bxW : Module.Basis (Fin r) ℝ W := Module.Basis.mk hxW_li hxW_top.ge
    let bx' : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := bxW.map isoW.toLinearEquiv
    let S' : Submodule ℤ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℤ (Set.range bx')
    have hcov_S' : covolume S' volume = sublatticeVolume x := by
      have hsq := covolume_span_sq_eq_det_gram bx'
      have hgram : Matrix.gram ℝ (⇑bx') = Matrix.gram ℝ x := by
        ext i j; simp [Matrix.gram_apply, bx', bxW, xW, isoW]
      rw [hgram, ← sublatticeVolume_sq] at hsq
      exact (pow_left_inj₀ (covolume_pos S' volume).le (sublatticeVolume_nonneg _)
        two_ne_zero).mp hsq
    let B_r := ConvexBody.euclideanUnitBall r
    have hB₀ : (0 : EuclideanSpace ℝ (Fin r)) ∈ interior (B_r : Set (EuclideanSpace ℝ (Fin r))) :=
      ConvexBody.zero_mem_interior_euclideanUnitBall r
    have hBs : ∀ v ∈ B_r, -v ∈ B_r := fun _ hv ↦ ConvexBody.neg_mem_euclideanUnitBall hv
    obtain ⟨a', ha'_li, ha'_spec⟩ := exists_linearIndependent_gauge_eq_successiveMin S' hB₀
    have hmink2 := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume S' volume hBs
    rw [hcov_S', show (2 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = 2 ^ r by
      rw [finrank_euclideanSpace_fin]] at hmink2
    have hprod_le : (∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))), ‖a' j‖) * V_r ≤
        2 ^ r * M := by
      calc (∏ j, ‖a' j‖) * V_r
          = (∏ j, successiveMin S' B_r j) * V_r := by
            congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← ConvexBody.gauge_euclideanUnitBall, (ha'_spec j).2]
        _ ≤ 2 ^ r * sublatticeVolume x := hmink2
        _ ≤ 2 ^ r * M := by gcongr
    let eDim : Fin r ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) :=
      finCongr (finrank_euclideanSpace_fin).symm
    let yW : Fin r → W := fun i ↦ isoW.symm (a' (eDim i))
    let y : Fin r → E := fun i ↦ (yW i : E)
    have hyW_li : LinearIndependent ℝ yW :=
      (ha'_li.comp eDim eDim.injective).map' isoW.symm.toLinearEquiv.toLinearMap
        (LinearMap.ker_eq_bot.mpr isoW.symm.injective)
    have hy_li : LinearIndependent ℝ y :=
      hyW_li.map' W.subtype (LinearMap.ker_eq_bot.mpr W.injective_subtype)
    have hyW_mem : ∀ i, yW i ∈ Submodule.span ℤ (Set.range xW) := by
      intro i
      have ha_mem : a' (eDim i) ∈ S' := (ha'_spec (eDim i)).1
      have hS'_eq : S' = (Submodule.span ℤ (Set.range xW)).map
          (isoW.toLinearEquiv.toLinearMap.restrictScalars ℤ) := by
        dsimp only [S']
        rw [Submodule.map_span]
        congr 1; ext z; simp [bx', bxW]
      rw [hS'_eq, Submodule.mem_map] at ha_mem
      obtain ⟨u, hu, hu_eq⟩ := ha_mem
      have hyu : yW i = u := by
        apply isoW.injective
        simpa [yW] using hu_eq.symm
      rwa [hyu]
    have hy_mem_span : ∀ i, y i ∈ Submodule.span ℤ (Set.range x) := by
      intro i
      have h1 := hyW_mem i
      have him := Submodule.mem_map_of_mem (f := W.subtype.restrictScalars ℤ) h1
      rw [Submodule.map_span] at him
      have hset : (W.subtype.restrictScalars ℤ) '' Set.range xW = Set.range x := by
        ext z; simp [xW]
      rwa [hset] at him
    have hy_mem_L : ∀ i, y i ∈ L := fun i ↦
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hxL) (hy_mem_span i)
    have hy_norm_eq : ∀ i, ‖y i‖ = ‖a' (eDim i)‖ := fun i ↦ by
      change ‖(yW i : E)‖ = _
      rw [show ‖(yW i : E)‖ = ‖yW i‖ from rfl]
      exact isoW.symm.norm_map _
    have hprod_y : (∏ i : Fin r, ‖y i‖) * V_r ≤ 2 ^ r * M := by
      have heq : ∏ i : Fin r, ‖y i‖ =
          ∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))), ‖a' j‖ := by
        simp_rw [hy_norm_eq]
        exact Fintype.prod_equiv eDim _ _ fun _ ↦ rfl
      rwa [heq]
    have hy_norm_le : ∀ i : Fin r, ‖y i‖ ≤ R₀ := by
      intro j
      have herase : lam0 ^ (r - 1) ≤ ∏ i ∈ Finset.univ.erase j, ‖y i‖ := by
        calc lam0 ^ (r - 1)
            = ∏ _ ∈ Finset.univ.erase j, lam0 := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ i ∈ Finset.univ.erase j, ‖y i‖ := by
              gcongr
              exact hlam0_min (y _) (hy_mem_L _) (hy_li.ne_zero _)
      have hmul_le : ‖y j‖ * (lam0 ^ (r - 1) * V_r) ≤ 2 ^ r * M := by
        calc ‖y j‖ * (lam0 ^ (r - 1) * V_r)
            ≤ ‖y j‖ * (∏ i ∈ Finset.univ.erase j, ‖y i‖) * V_r := by
              rw [mul_assoc]; gcongr
          _ = (∏ i : Fin r, ‖y i‖) * V_r := by
              rw [Finset.mul_prod_erase Finset.univ (fun i ↦ ‖y i‖) (Finset.mem_univ j)]
          _ ≤ 2 ^ r * M := hprod_y
      have hdiv : ‖y j‖ ≤ (2 : ℝ) ^ r * M / (V_r * lam0 ^ (r - 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hy_in_K : ∀ i : Fin r, y i ∈ (Submodule.span ℤ (Set.range x) : Set E) ∩ K := by
      intro i
      refine ⟨hy_mem_span i, hy_mem_L i, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      exact (hy_norm_le i).trans (le_mul_of_one_le_left hR₀_pos.le hr1)
    have hyW_top : (⊤ : Submodule ℝ W) ≤ Submodule.span ℝ (Set.range yW) := by
      have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range yW)) = r := by
        rw [finrank_span_eq_card hyW_li, Fintype.card_fin]
      exact (Submodule.eq_top_of_finrank_eq (hfin.trans hW_dim.symm)).ge
    let byBasis : Module.Basis (Fin r) ℝ W := Module.Basis.mk hyW_li hyW_top
    have hbyBasis_apply : ∀ i : Fin r, byBasis i = yW i := fun i ↦ by simp [byBasis]
    intro z hz
    have hzW_mem : z ∈ W := Submodule.span_subset_span ℤ ℝ _ hz
    let zW : W := ⟨z, hzW_mem⟩
    let qW := ZSpan.floor byBasis zW
    let wW := ZSpan.fract byBasis zW
    have hzw_eq : zW = (qW : W) + wW := by
      rw [show wW = zW - (qW : W) from ZSpan.fract_apply byBasis zW]
      abel
    have hq_span : (qW : E) ∈ Submodule.span ℤ (Set.range y) := by
      have hq_mem : (qW : W) ∈ Submodule.span ℤ (Set.range byBasis) := qW.property
      have hmap := Submodule.mem_map_of_mem (f := W.subtype.restrictScalars ℤ) hq_mem
      rw [Submodule.map_span] at hmap
      have hset : (W.subtype.restrictScalars ℤ) '' Set.range byBasis = Set.range y := by
        ext t; simp [hbyBasis_apply, y]
      rwa [hset] at hmap
    have hq_x : (qW : E) ∈ Submodule.span ℤ (Set.range x) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hy_mem_span) hq_span
    have hw_x : (wW : E) ∈ Submodule.span ℤ (Set.range x) := by
      have hsub : wW = zW - (qW : W) := ZSpan.fract_apply byBasis zW
      have hsubE : (wW : E) = z - (qW : E) := congrArg Subtype.val hsub
      rw [hsubE]
      exact Submodule.sub_mem _ hz hq_x
    have hw_L : (wW : E) ∈ L :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hxL) hw_x
    have hw_norm : ‖(wW : E)‖ ≤ (r : ℝ) * R₀ := by
      calc ‖(wW : E)‖ = ‖wW‖ := rfl
        _ ≤ ∑ i : Fin r, ‖byBasis i‖ := ZSpan.norm_fract_le byBasis zW
        _ = ∑ i : Fin r, ‖y i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hbyBasis_apply]; rfl
        _ ≤ ∑ _ : Fin r, R₀ := Finset.sum_le_sum fun i _ ↦ hy_norm_le i
        _ = (r : ℝ) * R₀ := by simp [nsmul_eq_mul]
    have hw_in_K : (wW : E) ∈ (Submodule.span ℤ (Set.range x) : Set E) ∩ K := by
      refine ⟨hw_x, hw_L, ?_⟩
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hz_eq : z = (qW : E) + (wW : E) := congrArg Subtype.val hzw_eq
    rw [hz_eq]
    refine Submodule.add_mem _ ?_ (Submodule.subset_span hw_in_K)
    exact Submodule.span_mono (Set.range_subset_iff.mpr hy_in_K) hq_span
  let P : Finset K → (Fin r → E) → Prop := fun A x ↦
    (∀ i, x i ∈ L) ∧ LinearIndependent ℝ x ∧ sublatticeVolume x ≤ M ∧
      (Submodule.span ℤ (Set.range x) : Set E) ∩ K = (Subtype.val '' (A : Set K))
  let g : Finset K → ℝ := fun A ↦
    if h : ∃ x, P A x then sublatticeVolume (Classical.choose h) else 0
  let Svals : Set ℝ :=
    {sublatticeVolume x | (x : Fin r → E) (_ : ∀ i, x i ∈ L) (_ : LinearIndependent ℝ x)
      (_ : sublatticeVolume x ≤ M)}
  have hSvals_sub : Svals ⊆ Set.range g := by
    rintro v ⟨x, hxL, hxli, hxM, rfl⟩
    let S_K : Set E := (Submodule.span ℤ (Set.range x) : Set E) ∩ K
    have hSK_sub : S_K ⊆ K := Set.inter_subset_right
    have hSK_fin : S_K.Finite := hK_fin.subset hSK_sub
    let A : Finset K :=
      (hSK_fin.preimage Subtype.val_injective.injOn).toFinset
    have hA_mem : ∀ a : K, a ∈ A ↔ (a : E) ∈ S_K := fun a ↦ by
      simp [A]
    have hA_eq : S_K = Subtype.val '' (A : Set K) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Subtype.exists]
      constructor
      · intro hz
        exact ⟨z, hSK_sub hz, (hA_mem ⟨z, hSK_sub hz⟩).mpr hz, rfl⟩
      · rintro ⟨a, ha, haS, rfl⟩
        exact (hA_mem ⟨a, ha⟩).mp haS
    have hPA : P A x := ⟨hxL, hxli, hxM, hA_eq⟩
    have hex : ∃ x', P A x' := ⟨x, hPA⟩
    refine ⟨A, ?_⟩
    rw [show g A = sublatticeVolume (Classical.choose hex) by simp [g, hex]]
    let x' := Classical.choose hex
    have hPx' := Classical.choose_spec hex
    have hsp1 := hspan_mem_K x hxL hxli hxM
    have hsp2 := hspan_mem_K x' hPx'.1 hPx'.2.1 hPx'.2.2.1
    have hsp_eq : Submodule.span ℤ (Set.range x') = Submodule.span ℤ (Set.range x) := by
      calc Submodule.span ℤ (Set.range x')
          = Submodule.span ℤ ((Submodule.span ℤ (Set.range x') : Set E) ∩ K) := hsp2
        _ = Submodule.span ℤ (Subtype.val '' (A : Set K)) := by rw [hPx'.2.2.2]
        _ = Submodule.span ℤ S_K := by rw [hA_eq]
        _ = Submodule.span ℤ (Set.range x) := hsp1.symm
    exact sublatticeVolume_eq_of_span_eq hPx'.2.1 hxli hsp_eq
  have : Finite K := hK_fin.to_subtype
  have hSvals_fin : Svals.Finite := (Set.finite_range g).subset hSvals_sub
  have hSvals_ne : Svals.Nonempty :=
    ⟨sublatticeVolume x_init, x_init, hx_init_L, hx_init_li, le_rfl, rfl⟩
  let Fvals := hSvals_fin.toFinset
  have hFvals_ne : Fvals.Nonempty := by
    rw [← Finset.coe_nonempty, hSvals_fin.coe_toFinset]
    exact hSvals_ne
  let m₀ := Fvals.min' hFvals_ne
  have hm₀_mem : m₀ ∈ Svals := (hSvals_fin.mem_toFinset).mp (Fvals.min'_mem hFvals_ne)
  obtain ⟨x₀, hx₀L, hx₀li, hx₀M, hm₀_eq⟩ := hm₀_mem
  refine ⟨x₀, hx₀L, hx₀li, fun x hxL hxli ↦ ?_⟩
  by_cases hxM : sublatticeVolume x ≤ M
  · have hmem : sublatticeVolume x ∈ Fvals :=
      (hSvals_fin.mem_toFinset).mpr ⟨x, hxL, hxli, hxM, rfl⟩
    rw [hm₀_eq]
    exact Fvals.min'_le _ hmem
  · exact hx₀M.trans (le_of_not_ge hxM)

/-- Attainment of the Rankin invariant on the initial prefix of a `ℤ`-basis of `L`. -/
theorem exists_basis_sublatticeVolume_eq_rankinInvariant (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      (sublatticeVolume (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) /
        (covolume L volume) ^ ((r : ℝ) / Module.finrank ℝ E)) ^ 2 = rankinInvariant L r := by
  let b0 := Free.chooseBasis ℤ L
  have hcard : Module.finrank ℝ E = Fintype.card (Free.ChooseBasisIndex ℤ L) := by
    rw [← ZLattice.rank ℝ L, finrank_eq_card_basis b0]
  let b_base : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L :=
    b0.reindex (Fintype.equivFinOfCardEq hcard.symm)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · refine ⟨b_base, ?_⟩
    rw [rankinInvariant_zero]
    simp [sublatticeVolume_def, Matrix.det_isEmpty]
  · obtain ⟨x₀, hx₀L, hx₀li, hx₀min⟩ := exists_min_sublatticeVolume_of_pos L hr0 hr
    obtain ⟨b, hb_le⟩ := exists_basis_sublatticeVolume_le L hr x₀ hx₀L hx₀li
    have hb_L : ∀ i : Fin r, (b (Fin.castLE hr i) : E) ∈ L := fun i ↦ (b _).property
    have hb_li : LinearIndependent ℝ (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) := by
      have hli := (b.ofZLatticeBasis ℝ L).linearIndependent.comp (Fin.castLE hr)
        (fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      have heq : (⇑(b.ofZLatticeBasis ℝ L) ∘ Fin.castLE hr) =
          (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) := funext fun i ↦
        b.ofZLatticeBasis_apply ℝ L _
      rwa [← heq]
    have hb_ge := hx₀min _ hb_L hb_li
    have hb_eq : sublatticeVolume (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) =
        sublatticeVolume x₀ := le_antisymm hb_le hb_ge
    refine ⟨b, ?_⟩
    set denom : ℝ := (covolume L volume) ^ ((r : ℝ) / Module.finrank ℝ E)
    have hdenom : 0 < denom := Real.rpow_pos_of_pos (covolume_pos L volume) _
    rw [rankinInvariant_def]
    symm
    refine le_antisymm ?_ (le_csInf ⟨(sublatticeVolume x₀ / denom) ^ 2, x₀, hx₀L, hx₀li, rfl⟩ ?_)
    · rw [hb_eq]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact sq_nonneg _⟩ ⟨x₀, hx₀L, hx₀li, rfl⟩
    · rintro _ ⟨x, hxL, hxli, rfl⟩
      rw [hb_eq]
      have hle := hx₀min x hxL hxli
      have h1 : 0 ≤ sublatticeVolume x₀ / denom := div_nonneg (sublatticeVolume_nonneg _) hdenom.le
      have h2 : sublatticeVolume x₀ / denom ≤ sublatticeVolume x / denom :=
        div_le_div_of_nonneg_right hle hdenom.le
      exact pow_le_pow_left₀ h1 h2 2

/-- The $r$-th Rankin invariant is strictly positive for all `r ≤ Module.finrank ℝ E`. -/
theorem rankinInvariant_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) : 0 < rankinInvariant L r := by
  obtain ⟨b, hb⟩ := exists_basis_sublatticeVolume_eq_rankinInvariant L hr
  have hli : LinearIndependent ℝ (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) := by
    have h := (b.ofZLatticeBasis ℝ L).linearIndependent.comp (Fin.castLE hr)
      (fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
    have heq : (⇑(b.ofZLatticeBasis ℝ L) ∘ Fin.castLE hr) =
        (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) := funext fun i ↦
      b.ofZLatticeBasis_apply ℝ L _
    rwa [← heq]
  have hvol : 0 < sublatticeVolume (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) :=
    (sublatticeVolume_pos_iff _).mpr hli
  have hdenom : 0 < (covolume L volume) ^ ((r : ℝ) / Module.finrank ℝ E) :=
    Real.rpow_pos_of_pos (covolume_pos L volume) _
  rw [← hb]
  exact sq_pos_of_pos (div_pos hvol hdenom)

/-- The $D$-th Rankin invariant of a full lattice in a $D$-dimensional space equals `1`. -/
theorem rankinInvariant_self (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    rankinInvariant L (Module.finrank ℝ E) = 1 := by
  set D : ℕ := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos D with hD0 | hD
  · simp [D, hD0]
  · obtain ⟨b, hb⟩ := exists_basis_sublatticeVolume_eq_rankinInvariant L (le_refl D)
    have hcov_b : sublatticeVolume (fun i : Fin D ↦ (b (Fin.castLE (le_refl D) i) : E)) =
        covolume L volume := by
      have hsq := covolume_sq_eq_det_gram L b
      have hgram : Matrix.gram ℝ (fun i : Fin D ↦ (b (Fin.castLE (le_refl D) i) : E)) =
          Matrix.gram ℝ (fun i : Fin D ↦ (b i : E)) := rfl
      rw [sublatticeVolume_def, hgram, ← hsq, Real.sqrt_sq (covolume_pos L volume).le]
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hpow : (covolume L volume) ^ ((D : ℝ) / D) = covolume L volume := by
      rw [div_self hD_ne, Real.rpow_one]
    rw [← hb, hcov_b, hpow, div_self (covolume_pos L volume).ne', one_pow]

/-- Uniform Minkowski upper bound on the Rankin invariant: for `r ≤ D`,
$\gamma_{D,r}(L) \le D^r$. -/
theorem rankinInvariant_le_finrank_pow (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    rankinInvariant L r ≤ (Module.finrank ℝ E : ℝ) ^ r := by
  set D : ℕ := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  · have hD : 0 < D := lt_of_lt_of_le hr0 hr
    let b0 := stdOrthonormalBasis ℝ E
    let iso : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] E := b0.repr.symm
    let L' : Submodule ℤ (EuclideanSpace ℝ (Fin D)) :=
      ZLattice.comap ℝ L iso.toLinearEquiv.toLinearMap
    have hR_eq : rankinInvariant L' r = rankinInvariant L r := rankinInvariant_comap L iso r
    rw [← hR_eq]
    let B_D := ConvexBody.euclideanUnitBall D
    have hB₀ : (0 : EuclideanSpace ℝ (Fin D)) ∈ interior (B_D : Set (EuclideanSpace ℝ (Fin D))) :=
      ConvexBody.zero_mem_interior_euclideanUnitBall D
    have hBs : ∀ v ∈ B_D, -v ∈ B_D := fun _ hv ↦ ConvexBody.neg_mem_euclideanUnitBall hv
    obtain ⟨a, ha_li, ha_spec⟩ := exists_linearIndependent_gauge_eq_successiveMin L' hB₀
    have hmink2 := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L' volume hBs
    simp only [finrank_euclideanSpace_fin] at hmink2
    let eDim : Fin D ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D))) :=
      finCongr (finrank_euclideanSpace_fin).symm
    let lam : Fin D → ℝ := fun i ↦ successiveMin L' B_D (eDim i)
    have hlam_pos : ∀ i, 0 < lam i := fun i ↦ successiveMin_pos L' hB₀ (eDim i)
    have hlam_mono : Monotone lam := by
      intro i j hij
      exact monotone_successiveMin L' hB₀ (show eDim i ≤ eDim j from hij)
    set V_D : ℝ := volume.real (B_D : Set (EuclideanSpace ℝ (Fin D)))
    have hV_D : 0 < V_D := ConvexBody.volume_real_euclideanUnitBall_pos D
    set C : ℝ := covolume L' volume
    have hC : 0 < C := covolume_pos L' volume
    have hprod_all : (∏ i : Fin D, lam i) * V_D ≤ 2 ^ D * C := by
      have heq : ∏ i : Fin D, lam i =
          ∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D))), successiveMin L' B_D j :=
        Fintype.prod_equiv eDim _ _ fun _ ↦ rfl
      rwa [heq]
    let x : Fin r → EuclideanSpace ℝ (Fin D) := fun i ↦ a (eDim (Fin.castLE hr i))
    have hxL' : ∀ i, x i ∈ L' := fun i ↦ (ha_spec _).1
    have hx_li : LinearIndependent ℝ x :=
      ha_li.comp _ (eDim.injective.comp fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    have hx_norm : ∀ i, ‖x i‖ = lam (Fin.castLE hr i) := fun i ↦ by
      rw [← ConvexBody.gauge_euclideanUnitBall]
      exact (ha_spec _).2
    have hinv_le : rankinInvariant L' r ≤
        (sublatticeVolume x / C ^ ((r : ℝ) / D)) ^ 2 := by
      rw [rankinInvariant_def]
      simp only [finrank_euclideanSpace_fin]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact sq_nonneg _⟩ ⟨x, hxL', hx_li, rfl⟩
    have h_had : sublatticeVolume x ≤ ∏ i : Fin r, lam (Fin.castLE hr i) := by
      calc sublatticeVolume x ≤ ∏ i : Fin r, ‖x i‖ := sublatticeVolume_le_prod_norm x
        _ = ∏ i : Fin r, lam (Fin.castLE hr i) := by
            refine Finset.prod_congr rfl fun i _ ↦ hx_norm i
    set P_r : ℝ := ∏ i : Fin r, lam (Fin.castLE hr i)
    set Q_rest : ℝ := ∏ j : Fin (D - r), lam ⟨r + j.val, by omega⟩
    have hP_pos : 0 < P_r := Finset.prod_pos fun i _ ↦ hlam_pos _
    have hQ_pos : 0 < Q_rest := Finset.prod_pos fun j _ ↦ hlam_pos _
    have hsplit : ∏ i : Fin D, lam i = P_r * Q_rest := by
      let eqSum : Fin r ⊕ Fin (D - r) ≃ Fin D :=
        { toFun := Sum.elim (Fin.castLE hr) (fun j ↦ ⟨r + j.val, by omega⟩)
          invFun := fun i ↦ if h : i.val < r then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val -
              r, by omega⟩
          left_inv := fun s ↦ by
            cases s with
            | inl i => simp [i.isLt]
            | inr j => simp [show ¬(r + j.val < r) by omega]
          right_inv := fun i ↦ by
            by_cases h : i.val < r
            · simp only [h, ↓reduceDIte, Sum.elim_inl]
              ext
              rfl
            · simp only [h, ↓reduceDIte, Sum.elim_inr]
              ext
              dsimp
              omega }
      rw [← Fintype.prod_equiv eqSum (fun s ↦ lam (eqSum s)) lam fun _ ↦ rfl,
        Fintype.prod_sum_type]
      rfl
    have h_geom : P_r ^ D ≤ (P_r * Q_rest) ^ r := by
      let i_last : Fin r := ⟨r - 1, by omega⟩
      have hP_le : ∀ i : Fin r, lam (Fin.castLE hr i) ≤ lam (Fin.castLE hr i_last) := fun i ↦
        hlam_mono (Fin.le_def.mpr (by simp [i_last]; omega))
      have hQ_ge : ∀ j : Fin (D - r), lam (Fin.castLE hr i_last) ≤ lam ⟨r + j.val, by omega⟩ :=
        fun j ↦ hlam_mono (Fin.le_def.mpr (by simp [i_last]; omega))
      have h1 : P_r ≤ (lam (Fin.castLE hr i_last)) ^ r := by
        calc P_r = ∏ i : Fin r, lam (Fin.castLE hr i) := rfl
          _ ≤ ∏ _ : Fin r, lam (Fin.castLE hr i_last) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (hlam_pos _).le) (fun i _ ↦ hP_le i)
          _ = (lam (Fin.castLE hr i_last)) ^ r := by simp
      have h2 : (lam (Fin.castLE hr i_last)) ^ (D - r) ≤ Q_rest := by
        calc (lam (Fin.castLE hr i_last)) ^ (D - r)
            = ∏ _ : Fin (D - r), lam (Fin.castLE hr i_last) := by simp
          _ ≤ ∏ j : Fin (D - r), lam ⟨r + j.val, by omega⟩ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (hlam_pos _).le) (fun j _ ↦ hQ_ge j)
          _ = Q_rest := rfl
      have hP_pow : P_r ^ (D - r) ≤ Q_rest ^ r := by
        calc P_r ^ (D - r) ≤ ((lam (Fin.castLE hr i_last)) ^ r) ^ (D - r) :=
              pow_le_pow_left₀ hP_pos.le h1 (D - r)
          _ = ((lam (Fin.castLE hr i_last)) ^ (D - r)) ^ r := by
              rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ Q_rest ^ r := pow_le_pow_left₀ (pow_nonneg (hlam_pos _).le _) h2 r
      calc P_r ^ D = P_r ^ (r + (D - r)) := by rw [Nat.add_sub_of_le hr]
        _ = P_r ^ r * P_r ^ (D - r) := pow_add _ _ _
        _ ≤ P_r ^ r * Q_rest ^ r := by gcongr
        _ = (P_r * Q_rest) ^ r := (mul_pow _ _ _).symm
    have h_P_bound : P_r ^ D ≤ (2 ^ D * C / V_D) ^ r := by
      have hPQ_le : P_r * Q_rest ≤ 2 ^ D * C / V_D := by
        rw [le_div_iff₀ hV_D, ← hsplit]
        exact hprod_all
      exact h_geom.trans (pow_le_pow_left₀ (by positivity) hPQ_le r)
    have h_cube := ConvexBody.two_div_sqrt_pow_le_volume_real_euclideanUnitBall D
    change (2 / Real.sqrt D) ^ D ≤ V_D at h_cube
    have h_two_pow : (2 ^ D / V_D) ^ 2 ≤ (D : ℝ) ^ D := by
      have hpos_div : 0 < (2 / Real.sqrt D) ^ D := by positivity
      have h1 : 2 ^ D / V_D ≤ (Real.sqrt D) ^ D := by
        rw [div_le_iff₀ hV_D]
        calc (2 : ℝ) ^ D = (Real.sqrt D * (2 / Real.sqrt D)) ^ D := by
              have hsq : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)).ne'
              rw [mul_div_cancel₀ _ hsq]
          _ = (Real.sqrt D) ^ D * (2 / Real.sqrt D) ^ D := mul_pow _ _ _
          _ ≤ (Real.sqrt D) ^ D * V_D := by gcongr
      calc (2 ^ D / V_D) ^ 2 ≤ ((Real.sqrt D) ^ D) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by positivity) hV_D.le) h1 2
        _ = (Real.sqrt D ^ 2) ^ D := by rw [← pow_mul, mul_comm D 2, pow_mul]
        _ = (D : ℝ) ^ D := by rw [Real.sq_sqrt (Nat.cast_nonneg D)]
    have h_sub_pow : (sublatticeVolume x) ^ (2 * D) ≤ ((D : ℝ) ^ D * C ^ 2) ^ r := by
      calc (sublatticeVolume x) ^ (2 * D)
          = ((sublatticeVolume x) ^ D) ^ 2 := by rw [← pow_mul, mul_comm 2 D]
        _ ≤ (P_r ^ D) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (sublatticeVolume_nonneg x) D)
              (pow_le_pow_left₀ (sublatticeVolume_nonneg x) h_had D) 2
        _ ≤ ((2 ^ D * C / V_D) ^ r) ^ 2 := by gcongr
        _ = (((2 ^ D / V_D) ^ 2) * C ^ 2) ^ r := by
            rw [← pow_mul, mul_comm r 2, pow_mul, mul_div_right_comm, mul_pow]
        _ ≤ ((D : ℝ) ^ D * C ^ 2) ^ r := by gcongr
    have h_rpow := Real.rpow_le_rpow (pow_nonneg (sublatticeVolume_nonneg x) _) h_sub_pow
      (by positivity : (0 : ℝ) ≤ 1 / (D : ℝ))
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hLHS : ((sublatticeVolume x) ^ (2 * D)) ^ ((1 : ℝ) / D) = (sublatticeVolume x) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sublatticeVolume_nonneg x),
        show ((2 * D : ℕ) : ℝ) * ((1 : ℝ) / D) = 2 by push_cast; field_simp [hD_ne],
        Real.rpow_ofNat]
    have hRHS : (((D : ℝ) ^ D * C ^ 2) ^ r) ^ ((1 : ℝ) / D) =
        (D : ℝ) ^ r * C ^ ((2 : ℝ) * r / D) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (sq_nonneg C),
        ← Real.rpow_natCast (D : ℝ) D, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast C 2, ← Real.rpow_mul hC.le,
        show (D : ℝ) * ((r : ℝ) * ((1 : ℝ) / D)) = r by field_simp [hD_ne],
        Real.rpow_natCast,
        show ((2 : ℕ) : ℝ) * ((r : ℝ) * ((1 : ℝ) / D)) = (2 : ℝ) * r / D by norm_num; ring]
    rw [hLHS, hRHS] at h_rpow
    have hdenom_sq : (C ^ ((r : ℝ) / D)) ^ 2 = C ^ ((2 : ℝ) * r / D) := by
      rw [← Real.rpow_natCast (C ^ _) 2, ← Real.rpow_mul hC.le]
      congr 1
      push_cast
      ring
    have h_ratio_le : (sublatticeVolume x / C ^ ((r : ℝ) / D)) ^ 2 ≤ (D : ℝ) ^ r := by
      rw [div_pow, hdenom_sq, div_le_iff₀ (Real.rpow_pos_of_pos hC _)]
      exact h_rpow
    simpa [finrank_euclideanSpace_fin] using hinv_le.trans h_ratio_le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Block-determinant duality identity for sublattice volumes of a basis and its dual basis:
for any `ℝ`-basis `B : Basis (Fin D) ℝ E` with inner-product dual basis `B*` and any `r ≤ D`,
$\mathrm{vol}(B) \cdot \mathrm{vol}(B^*_r, \dots, B^*_{D-1}) = \mathrm{vol}(B_0, \dots, B_{r-1})$.
-/
theorem sublatticeVolume_dual_complement {D r : ℕ} (B : Module.Basis (Fin D) ℝ E)
    (hr : r ≤ D) :
    sublatticeVolume (⇑B) *
        sublatticeVolume (fun i : Fin (D - r) ↦
          LinearMap.BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner B
            ⟨r + i.val, by omega⟩) =
      sublatticeVolume (fun i : Fin r ↦ B (Fin.castLE hr i)) := by
  classical
  let Bstar := LinearMap.BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner B
  let G : Matrix (Fin D) (Fin D) ℝ := Matrix.gram ℝ (⇑B)
  let Gstar : Matrix (Fin D) (Fin D) ℝ := Matrix.gram ℝ (⇑Bstar)
  have hGGstar : G * Gstar = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hBi : B i = ∑ k : Fin D, G i k • Bstar k := by
      have hs := (Bstar.sum_repr (B i)).symm
      refine hs.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      congr 1
      rw [LinearMap.BilinForm.dualBasis_repr_apply, innerₗ_apply_apply]
      rfl
    have h_inner : ⟪B i, Bstar j⟫ = if i = j then 1 else 0 := by
      rw [real_inner_comm]
      simpa [Bstar, innerₗ_apply_apply] using
        LinearMap.BilinForm.apply_dualBasis_left TauCeti.nondegenerate_inner B j i
    rw [← h_inner]
    conv_rhs => rw [hBi]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left]
    rfl
  let p : Fin D → Prop := fun i ↦ i.val < r
  let M : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦
    if p j then (1 : Matrix (Fin D) (Fin D) ℝ) i j else Gstar i j
  have hM_tri : ∀ i, ¬p i → ∀ j, p j → M i j = 0 := by
    intro i hi j hj
    simp only [M, Matrix.of_apply, hj, ↓reduceIte, Matrix.one_apply]
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hne]
  have hM_det : M.det = (M.toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i)).det := by
    rw [Matrix.twoBlockTriangular_det M p hM_tri]
    have h1 : M.toBlock p p = 1 := by
      ext i j
      simp only [Matrix.toBlock_apply, Matrix.of_apply, M, j.property, ↓reduceIte,
        Matrix.one_apply, Subtype.ext_iff]
    rw [h1, Matrix.det_one, one_mul]
  have hGstar_block : M.toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i) =
      Gstar.toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i) := by
    ext i j
    simp [M, j.property]
  have hGM_tri : ∀ i, p i → ∀ j, ¬p j → (G * M) i j = 0 := by
    intro i hi j hj
    rw [Matrix.mul_apply]
    have hcol : ∀ k : Fin D, M k j = Gstar k j := fun k ↦ by
      simp [M, hj]
    simp_rw [hcol]
    have h1 := congrFun (congrFun hGGstar i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simpa [G, Gstar, hne] using h1
  have hGM_det : (G * M).det = (G.toBlock p p).det := by
    rw [Matrix.twoBlockTriangular_det' (G * M) p hGM_tri]
    have h_bot : (G * M).toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i) = 1 := by
      ext i j
      simp only [Matrix.toBlock_apply, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]
      have hcol : ∀ k : Fin D, M k j = Gstar k j := fun k ↦ by simp [M, j.property]
      simp_rw [hcol]
      have h1 := congrFun (congrFun hGGstar i.val) j.val
      simpa [G, Gstar, Matrix.mul_apply, Matrix.one_apply] using h1
    have h_top : (G * M).toBlock p p = G.toBlock p p := by
      ext i j
      simp only [Matrix.toBlock_apply, Matrix.mul_apply]
      have hcol : ∀ k : Fin D, M k j = if k = j.val then 1 else 0 := fun k ↦ by
        simp [M, j.property, Matrix.one_apply]
      simp [hcol]
    rw [h_top, h_bot, Matrix.det_one, mul_one]
  let e1 : Fin r ≃ {i : Fin D // p i} :=
    { toFun := fun i ↦ ⟨Fin.castLE hr i, i.isLt⟩
      invFun := fun i ↦ ⟨i.val.val, i.property⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  let e2 : Fin (D - r) ≃ {i : Fin D // ¬p i} :=
    { toFun := fun i ↦ ⟨⟨r + i.val, by omega⟩, by simp [p]⟩
      invFun := fun i ↦ ⟨i.val.val - r, by have := i.property; simp only [p, not_lt] at this; omega⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun i ↦ by ext; have := i.property; simp only [p, not_lt] at this; simp; omega }
  have hdet_top : (G.toBlock p p).det =
      (Matrix.gram ℝ (fun i : Fin r ↦ B (Fin.castLE hr i))).det := by
    rw [← Matrix.det_reindex_self e1.symm (G.toBlock p p)]
    congr 1
  have hdet_bot : (Gstar.toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i)).det =
      (Matrix.gram ℝ (fun i : Fin (D - r) ↦ Bstar ⟨r + i.val, by omega⟩)).det := by
    rw [← Matrix.det_reindex_self e2.symm (Gstar.toBlock (fun i ↦ ¬p i) (fun i ↦ ¬p i))]
    congr 1
  have hsq_eq :
      (sublatticeVolume (⇑B) *
          sublatticeVolume (fun i : Fin (D - r) ↦ Bstar ⟨r + i.val, by omega⟩)) ^ 2 =
        (sublatticeVolume (fun i : Fin r ↦ B (Fin.castLE hr i))) ^ 2 := by
    rw [mul_pow, sublatticeVolume_sq, sublatticeVolume_sq, sublatticeVolume_sq,
      ← hdet_top, ← hdet_bot, ← hGM_det, Matrix.det_mul, hM_det, hGstar_block]
  exact (pow_left_inj₀ (mul_nonneg (sublatticeVolume_nonneg _) (sublatticeVolume_nonneg _))
    (sublatticeVolume_nonneg _) two_ne_zero).mp hsq_eq

private lemma rankinInvariant_dual_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    rankinInvariant (dual L) (Module.finrank ℝ E - r) ≤ rankinInvariant L r := by
  set D : ℕ := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos D with hD0 | hD
  · have hr0 : r = 0 := by omega
    have hDr0 : D - r = 0 := by omega
    rw [hDr0, hr0, rankinInvariant_zero, rankinInvariant_zero]
  · obtain ⟨b, hb⟩ := exists_basis_sublatticeVolume_eq_rankinInvariant L hr
    let B : Module.Basis (Fin D) ℝ E := b.ofZLatticeBasis ℝ L
    let Bstar := LinearMap.BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner B
    have hdual_span : dual L = Submodule.span ℤ (Set.range Bstar) := by
      conv_lhs => rw [← b.ofZLatticeBasis_span ℝ L]
      exact dual_span_basis B
    let y : Fin (D - r) → E := fun i ↦ Bstar ⟨r + i.val, by omega⟩
    have hy_mem : ∀ i, y i ∈ dual L := fun i ↦ by
      rw [hdual_span]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hy_li : LinearIndependent ℝ y := by
      refine Bstar.linearIndependent.comp (fun i : Fin (D - r) ↦ ⟨r + i.val, by omega⟩) ?_
      intro i j hij
      have hval : r + i.val = r + j.val := congrArg Fin.val hij
      exact Fin.ext (by omega)
    have hle_y : rankinInvariant (dual L) (D - r) ≤
        (sublatticeVolume y / (covolume (dual L) volume) ^ (((D - r : ℕ) : ℝ) / D)) ^ 2 := by
      rw [rankinInvariant_def]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact sq_nonneg _⟩ ⟨y, hy_mem, hy_li, rfl⟩
    have hvol_comp := sublatticeVolume_dual_complement B hr
    have hvol_B : sublatticeVolume (⇑B) = covolume L volume := by
      have hsq := covolume_sq_eq_det_gram L b
      have hgram : Matrix.gram ℝ (⇑B) = Matrix.gram ℝ (fun i ↦ (b i : E)) := by
        ext i j; simp [B, Basis.ofZLatticeBasis_apply, Matrix.gram_apply]
      rw [sublatticeVolume_def, hgram, ← hsq, Real.sqrt_sq (covolume_pos L volume).le]
    have hB_eq : (fun i : Fin r ↦ B (Fin.castLE hr i)) =
        (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) := by
      ext i; exact b.ofZLatticeBasis_apply ℝ L _
    rw [hvol_B, hB_eq] at hvol_comp
    have hC : 0 < covolume L volume := covolume_pos L volume
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have h_sub_y : sublatticeVolume y =
        sublatticeVolume (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) / covolume L volume :=
      eq_div_of_mul_eq hC.ne' (by rw [mul_comm]; exact hvol_comp)
    have hexp : (covolume L volume) ^ (((D - r : ℕ) : ℝ) / D) =
        covolume L volume / (covolume L volume) ^ ((r : ℝ) / D) := by
      have hcast : ((D - r : ℕ) : ℝ) = (D : ℝ) - (r : ℝ) := Nat.cast_sub hr
      rw [hcast, sub_div, div_self hD_ne, Real.rpow_sub hC, Real.rpow_one]
    have hratio :
        sublatticeVolume y / (covolume (dual L) volume) ^ (((D - r : ℕ) : ℝ) / D) =
          sublatticeVolume (fun i : Fin r ↦ (b (Fin.castLE hr i) : E)) /
            (covolume L volume) ^ ((r : ℝ) / D) := by
      rw [covolume_dual L, Real.inv_rpow hC.le, div_inv_eq_mul, h_sub_y, hexp]
      have hpow_ne : (covolume L volume) ^ ((r : ℝ) / D) ≠ 0 :=
        (Real.rpow_pos_of_pos hC _).ne'
      field_simp [hC.ne', hpow_ne]
    rw [hratio, hb] at hle_y
    exact hle_y

/-- **Rankin duality for a lattice**: for every full discrete lattice `L` in a $D$-dimensional
real inner product space and every `r ≤ D`,
$\gamma_{D, D - r}(L^*) = \gamma_{D, r}(L)$. -/
theorem rankinInvariant_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    rankinInvariant (dual L) (Module.finrank ℝ E - r) = rankinInvariant L r := by
  refine le_antisymm (rankinInvariant_dual_le L hr) ?_
  have hr' : Module.finrank ℝ E - r ≤ Module.finrank ℝ E := Nat.sub_le _ _
  have h2 := rankinInvariant_dual_le (dual L) hr'
  rwa [dual_dual L, Nat.sub_sub_self hr] at h2

end RankinInvariant

/-- The dimension-$D$, rank-$r$ **Rankin constant**
$\gamma_{D, r} = \sup \{\gamma_{D, r}(L) \mid
  L \le \mathbb{R}^D \text{ full discrete lattice}\}$. -/
def latticeRankinConstant (D r : ℕ) : ℝ :=
  sSup {rankinInvariant L r | (L : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
    (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)}

theorem latticeRankinConstant_def (D r : ℕ) :
    latticeRankinConstant D r =
      sSup {rankinInvariant L r | (L : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
        (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)} := (rfl)

private lemma bddAbove_rankinInvariant {D r : ℕ} (hr : r ≤ D) :
    BddAbove {rankinInvariant L r | (L : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)} := by
  refine ⟨(D : ℝ) ^ r, ?_⟩
  rintro _ ⟨L, _, _, rfl⟩
  simpa [finrank_euclideanSpace_fin] using rankinInvariant_le_finrank_pow L (by simpa using hr)

/-- Every full discrete lattice in any $D$-dimensional real inner product space satisfies
`rankinInvariant L r ≤ latticeRankinConstant D r` for `r ≤ D`. -/
theorem rankinInvariant_le_latticeRankinConstant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    rankinInvariant L r ≤ latticeRankinConstant (Module.finrank ℝ E) r := by
  let D : ℕ := Module.finrank ℝ E
  let b0 := stdOrthonormalBasis ℝ E
  let iso : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] E := b0.repr.symm
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin D)) :=
    ZLattice.comap ℝ L iso.toLinearEquiv.toLinearMap
  have hR : rankinInvariant L' r = rankinInvariant L r := rankinInvariant_comap L iso r
  rw [← hR, latticeRankinConstant_def]
  exact le_csSup (bddAbove_rankinInvariant hr) ⟨L', inferInstance, inferInstance, rfl⟩

/-- The Rankin constant $\gamma_{D, r}$ is strictly positive for all `r ≤ D`. -/
theorem latticeRankinConstant_pos {D r : ℕ} (hr : r ≤ D) : 0 < latticeRankinConstant D r := by
  let o := EuclideanSpace.basisFun (Fin D) ℝ
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin D)) := Submodule.span ℤ (Set.range o)
  have hpos : 0 < rankinInvariant L₀ r :=
    rankinInvariant_pos L₀ (by simpa using hr)
  have hle : rankinInvariant L₀ r ≤ latticeRankinConstant D r := by
    simpa [finrank_euclideanSpace_fin] using
      rankinInvariant_le_latticeRankinConstant L₀ (by simpa using hr)
  exact hpos.trans_le hle

/-- The rank-$1$ Rankin constant coincides with Hermite's constant: $\gamma_{D, 1} = \gamma_D$. -/
theorem latticeRankinConstant_one (D : ℕ) : latticeRankinConstant D 1 = latticeHermite D := by
  rw [latticeRankinConstant_def, latticeHermite_def]
  congr 1
  ext t
  simp [rankinInvariant_one]

/-- **Rankin's duality theorem**: for all `r ≤ D`, $\gamma_{D, D - r} = \gamma_{D, r}$. -/
theorem latticeRankinConstant_duality {D r : ℕ} (hr : r ≤ D) :
    latticeRankinConstant D (D - r) = latticeRankinConstant D r := by
  rw [latticeRankinConstant_def, latticeRankinConstant_def]
  congr 1
  ext t
  constructor
  · rintro ⟨L, hD, hL, rfl⟩
    refine ⟨dual L, inferInstance, inferInstance, ?_⟩
    have hd := rankinInvariant_dual (dual L) (by simpa using hr)
    rw [dual_dual L] at hd
    simpa [finrank_euclideanSpace_fin] using hd.symm
  · rintro ⟨L, hD, hL, rfl⟩
    refine ⟨dual L, inferInstance, inferInstance, ?_⟩
    simpa [finrank_euclideanSpace_fin] using rankinInvariant_dual L (by simpa using hr)

/-- For any full lattice `L` in dimension `D ≥ 1`, its $(D - 1)$-th Rankin invariant is bounded
above by Hermite's constant: $\gamma_{D, D-1}(L) \le \gamma_D$. -/
theorem rankinInvariant_sub_one_le_latticeHermite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hD : 1 ≤ Module.finrank ℝ E) :
    rankinInvariant L (Module.finrank ℝ E - 1) ≤ latticeHermite (Module.finrank ℝ E) := by
  have h1 : rankinInvariant L (Module.finrank ℝ E - 1) ≤
      latticeRankinConstant (Module.finrank ℝ E) (Module.finrank ℝ E - 1) :=
    rankinInvariant_le_latticeRankinConstant L (Nat.sub_le _ _)
  have h2 : latticeRankinConstant (Module.finrank ℝ E) (Module.finrank ℝ E - 1) =
      latticeHermite (Module.finrank ℝ E) := by
    have hdu := latticeRankinConstant_duality (D := Module.finrank ℝ E) (r := 1) hD
    rwa [latticeRankinConstant_one] at hdu
  exact h1.trans_eq h2

/-- Existence of a `ℤ`-basis of `L` whose first `d` vectors minimize $d$-sublattice volume and
whose final Gram–Schmidt vector satisfies
$\|b_d^*\| \ge \mathrm{covol}(L)^{1/(d+1)} / \sqrt{\gamma_{d+1}}$. -/
theorem exists_basis_gramSchmidt_last_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = d + 1) :
    ∃ b : Module.Basis (Fin (d + 1)) ℤ L,
      (covolume L volume) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / Real.sqrt (latticeHermite (d + 1)) ≤
        ‖InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d)‖ ∧
      sublatticeVolume (fun i : Fin d ↦ (b i.castSucc : E)) =
        Real.sqrt (rankinInvariant L d) * (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
  have hr : d ≤ Module.finrank ℝ E := by omega
  obtain ⟨b', hb'⟩ := exists_basis_sublatticeVolume_eq_rankinInvariant L hr
  let b : Module.Basis (Fin (d + 1)) ℤ L := b'.reindex (finCongr hdim)
  have hb'_sub : (fun i : Fin d ↦ (b' (Fin.castLE hr i) : E)) =
      (fun i : Fin d ↦ (b i.castSucc : E)) := by
    ext i
    simp only [b, Basis.reindex_apply, finCongr_symm, Fin.castLE]
    congr 2
  have hC : 0 < covolume L volume := covolume_pos L volume
  have hR_le : rankinInvariant L d ≤ latticeHermite (d + 1) := by
    simpa [hdim] using rankinInvariant_sub_one_le_latticeHermite L (by omega)
  have hH_pos : 0 < latticeHermite (d + 1) := latticeHermite_pos (by omega)
  have hvol_eq : sublatticeVolume (fun i : Fin d ↦ (b i.castSucc : E)) =
      Real.sqrt (rankinInvariant L d) * (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
    rw [← hb'_sub]
    have hpos_div : 0 ≤ sublatticeVolume (fun i : Fin d ↦ (b' (Fin.castLE hr i) : E)) /
        (covolume L volume) ^ ((d : ℝ) / Module.finrank ℝ E) :=
      div_nonneg (sublatticeVolume_nonneg _) (Real.rpow_pos_of_pos hC _).le
    have hsq : sublatticeVolume (fun i : Fin d ↦ (b' (Fin.castLE hr i) : E)) /
          (covolume L volume) ^ ((d : ℝ) / Module.finrank ℝ E) =
        Real.sqrt (rankinInvariant L d) := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (rankinInvariant_pos L hr).le hpos_div]
      exact hb'.symm
    have hexp_eq : ((d : ℝ) / (Module.finrank ℝ E : ℝ)) = (d : ℝ) / ((d : ℝ) + 1) := by
      rw [hdim]
      push_cast
      rfl
    rw [hexp_eq] at hsq
    exact (div_eq_iff (Real.rpow_pos_of_pos hC _).ne').mp hsq
  refine ⟨b, ?_, hvol_eq⟩
  have hcov_fact := covolume_eq_sqrt_det_gram_init_mul_gramSchmidt_last L b
  rw [← sublatticeVolume_def, hvol_eq] at hcov_fact
  have hC_split : covolume L volume =
      (covolume L volume) ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
        (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
    rw [← Real.rpow_add hC]
    have hexp : (1 : ℝ) / ((d : ℝ) + 1) + (d : ℝ) / ((d : ℝ) + 1) = 1 := by
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd1]
      ring
    rw [hexp, Real.rpow_one]
  have hsqrt_le : Real.sqrt (rankinInvariant L d) ≤ Real.sqrt (latticeHermite (d + 1)) :=
    Real.sqrt_le_sqrt hR_le
  have hprod_le :
      (covolume L volume) ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
          (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤
        Real.sqrt (latticeHermite (d + 1)) * (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) *
          ‖InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d)‖ := by
    calc (covolume L volume) ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
            (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1))
        = covolume L volume := hC_split.symm
      _ = Real.sqrt (rankinInvariant L d) * (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) *
            ‖InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d)‖ := hcov_fact
      _ ≤ Real.sqrt (latticeHermite (d + 1)) * (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) *
            ‖InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d)‖ := by gcongr
  have hpos_pow : 0 < (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
    Real.rpow_pos_of_pos hC _
  have hreord :
      (covolume L volume) ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
          (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤
        (Real.sqrt (latticeHermite (d + 1)) *
          ‖InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d)‖) *
          (covolume L volume) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
    linarith [hprod_le]
  have hcancel : (covolume L volume) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤
      Real.sqrt (latticeHermite (d + 1)) *
        ‖InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d)‖ :=
    (mul_le_mul_iff_left₀ hpos_pow).mp hreord
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hH_pos)]
  linarith

end ZLattice
