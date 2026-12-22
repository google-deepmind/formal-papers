module

public import PaperLib.FieldTheory.Galois.PClosedField
public import PaperLib.RingTheory.HahnSeries.Henselian
public import PaperLib.RingTheory.Henselian.Valuation
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.RingTheory.HahnSeries.Map

import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Valuation.Orthogonality

/-!
# Spherical Completeness, Defectlessness, $p$-Closedness, and Tignol Hermitian Forms

For a linearly ordered additive commutative group `Γ` and a field `K` (or star ring `D`), this
module establishes:

1. **Spherical completeness**: any pairwise compatible family of order balls in `R⟦Γ⟧` has a common
   point (`HahnSeries.exists_mem_nested_balls`, `HahnSeries.isSphericallyComplete`), yielding
   valuation-theoretic spherical completeness (`HahnSeries.exists_mem_nested_balls_valuation`).
2. **Valuation-orthogonal bases, defectlessness, and $p$-closedness**:
   every finite field extension `L / K⟦Γ⟧` admits a valuation-orthogonal basis for the unique
   Henselian valuation extension `O_L`, yielding `[L : K⟦Γ⟧] = [k_L : K] · e` in all
   characteristics (`HahnSeries.finrank_eq_residue_mul_ramification`) and permanence of
   $p$-closedness for prime-to-$p$ divisible `Γ` (`HahnSeries.isPClosed_hahnSeries`).
3. **Prime-localized lexicographic value groups**: `PrimeLocalizedRat p` (`ℤ_{(p)} ⊆ ℚ`) and
   `LexLocalizedGroup p n` (`Lex (Fin n → ℤ_{(p)})`), their prime-to-$p$ divisibility, distinct
   cosets modulo `p • Γ_{p, n}` of standard basis vectors, and $p$-closedness of `K⟦Γ_{p, n}⟧`.
4. **Involution-invariant valuation, base-change isomorphism, and Tignol anisotropy**:
   coefficientwise `StarRing` on `D⟦Γ⟧` preserving `orderTop`, canonical `K⟦Γ⟧`-algebra isomorphism
   `K⟦Γ⟧ ⊗[K] D ≃ₐ[K⟦Γ⟧] D⟦Γ⟧` (giving a `DivisionRing` structure when `D` is a finite-dimensional
   division algebra), and Tignol's exact order formula and anisotropy theorem for diagonal Hermitian
   forms with exponents in pairwise distinct cosets modulo `2 • Γ`.

## Main declarations

- `HahnSeries.exists_mem_nested_balls`, `HahnSeries.isSphericallyComplete`,
  `HahnSeries.exists_mem_nested_balls_valuation`
- `HahnSeries.instHenselianLocalRingValuationSubring`, `HahnSeries.IsValuationOrthogonal`,
  `HahnSeries.exists_valuationOrthogonal_basis`, `HahnSeries.valueGroupHom`,
  `HahnSeries.residueFieldHom`, `HahnSeries.finrank_eq_residue_mul_ramification`,
  `HahnSeries.exists_ramification_eq_pow`, `HahnSeries.isPClosed_hahnSeries`
- `HahnSeries.PrimeLocalizedRat`, `HahnSeries.exists_nsmul_eq_primeLocalizedRat`,
  `HahnSeries.not_exists_nsmul_eq_one_primeLocalizedRat`, `HahnSeries.LexLocalizedGroup`,
  `HahnSeries.lexLocalizedBasis`, `HahnSeries.exists_nsmul_eq_lexLocalizedGroup`,
  `HahnSeries.not_exists_sub_eq_nsmul_lexLocalizedBasis`,
  `HahnSeries.isPClosed_hahnSeries_lexLocalizedGroup`
- `HahnSeries.instStarRingHahnSeries`, `HahnSeries.orderTop_star`,
  `HahnSeries.isScalarTower_coefficientAlgebra`, `HahnSeries.tensorProductAlgEquiv`,
  `HahnSeries.tensorProductAlgEquiv_star`, `HahnSeries.tensorProductAlgEquiv_lTensor_star`,
  `HahnSeries.noZeroDivisors_tensorProduct`, `HahnSeries.divisionRingTensorProduct`,
  `HahnSeries.divisionRingOfFinite`, `HahnSeries.orderTop_tignolHermitian`,
  `HahnSeries.tignolHermitian_anisotropic`,
  `HahnSeries.tignolHermitian_anisotropic_lexLocalizedGroup`,
  `HahnSeries.tignolHermitian_anisotropic_tensorProduct`
- Witnesses: `HahnSeries.isPClosed_two_real_lexLocalizedGroup`,
  `HahnSeries.not_isPClosed_two_real_int`, `HahnSeries.tignolHermitian_anisotropic_real_fin2`,
  `HahnSeries.exists_isotropic_tignolHermitian_zmod5_fin2`,
  `HahnSeries.isValuationOrthogonal_single_witness`, `HahnSeries.not_isValuationOrthogonal_witness`
-/

@[expose] public section

open Polynomial
open scoped TensorProduct WithZero

namespace HahnSeries

/-! ### 1. Spherical Completeness of Hahn Series -/

section SphericalCompleteness

private lemma le_map_orderTop_iff {Γ Δ R : Type*} [LinearOrder Γ] [LinearOrder Δ] [Zero R]
    {ι : Γ → Δ} (hι : StrictMono ι) {z : R⟦Γ⟧} {d : Δ} :
    (d : WithTop Δ) ≤ WithTop.map ι z.orderTop ↔ ∀ g : Γ, ι g < d → z.coeff g = 0 := by
  refine ⟨fun h g hg ↦ ?_, fun h ↦ ?_⟩
  · by_cases hz : z = 0
    · simp [hz]
    · have hord := orderTop_of_ne_zero hz
      rw [hord, WithTop.map_coe, WithTop.coe_le_coe] at h
      exact coeff_eq_zero_of_lt_orderTop <|
        by rw [hord, WithTop.coe_lt_coe]; exact hι.lt_iff_lt.mp (hg.trans_le h)
  · by_cases hz : z = 0
    · simp [hz]
    · rw [orderTop_of_ne_zero hz, WithTop.map_coe, WithTop.coe_le_coe]
      by_contra hlt
      exact ((mem_support z _).mp (z.isWF_support.min_mem (support_nonempty_iff.mpr hz)))
        (h _ (lt_of_not_ge hlt))

/-- **Spherical completeness of Hahn series (general threshold order).** Any family of pairwise
compatible order balls in `R⟦Γ⟧` along a strictly monotone map `ι : Γ → Δ` has a common point. -/
theorem exists_mem_nested_balls {Γ Δ R α : Type*} [LinearOrder Γ] [LinearOrder Δ]
    [AddCommGroup R] {ι : Γ → Δ} (hι : StrictMono ι) (x : α → R⟦Γ⟧) (γ : α → Δ)
    (hcompat : ∀ i j, (min (γ i) (γ j) : WithTop Δ) ≤ WithTop.map ι (x i - x j).orderTop) :
    ∃ y : R⟦Γ⟧, ∀ i, (γ i : WithTop Δ) ≤ WithTop.map ι (y - x i).orderTop := by
  classical
  have hagree : ∀ i j (g : Γ), ι g < γ i → ι g < γ j → (x i).coeff g = (x j).coeff g := by
    intro i j g hgi hgj
    have hsub := (le_map_orderTop_iff hι).mp (hcompat i j) g (lt_min hgi hgj)
    rw [coeff_sub] at hsub; exact sub_eq_zero.mp hsub
  let f : Γ → R := fun g ↦ if h : ∃ i : α, ι g < γ i then (x h.choose).coeff g else 0
  have hf_pwo : (Function.support f).IsPWO := by
    rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
    intro seq hanti hmem
    obtain ⟨i₀, hi₀⟩ : ∃ i : α, ι (seq 0) < γ i := by
      by_contra hno; exact hmem 0 (by simp [f, hno])
    refine (Set.isWF_iff_no_descending_seq.mp (x i₀).isWF_support) seq hanti fun n ↦ ?_
    have hle : seq n ≤ seq 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
      · rw [← h0]
      · exact (hanti hpos).le
    have hlt : ι (seq n) < γ i₀ := (hι.monotone hle).trans_lt hi₀
    have hex : ∃ i : α, ι (seq n) < γ i := ⟨i₀, hlt⟩
    have heq : f (seq n) = (x i₀).coeff (seq n) := by
      simp only [f, hex, ↓reduceDIte]; exact hagree hex.choose i₀ (seq n) hex.choose_spec hlt
    rw [mem_support, ← heq]; exact hmem n
  refine ⟨⟨f, hf_pwo⟩, fun i ↦ (le_map_orderTop_iff hι).mpr fun g hg ↦ ?_⟩
  have hex : ∃ j : α, ι g < γ j := ⟨i, hg⟩
  rw [coeff_sub]; change f g - (x i).coeff g = 0
  simp only [f, hex, ↓reduceDIte]; rw [hagree hex.choose i g hex.choose_spec hg, sub_self]

/-- **Spherical completeness of `R⟦Γ⟧` for its intrinsic `orderTop`.** Every family of pairwise
compatible balls in `R⟦Γ⟧` with radii in `Γ` has a nonempty intersection. -/
theorem isSphericallyComplete {Γ R α : Type*} [LinearOrder Γ] [AddCommGroup R]
    (x : α → R⟦Γ⟧) (γ : α → Γ)
    (hcompat : ∀ i j, (min (γ i) (γ j) : WithTop Γ) ≤ (x i - x j).orderTop) :
    ∃ y : R⟦Γ⟧, ∀ i, (γ i : WithTop Γ) ≤ (y - x i).orderTop := by
  simpa using exists_mem_nested_balls (ι := id) strictMono_id x γ (by simpa using hcompat)

/-- **Valuation-theoretic spherical completeness of `K⟦Γ⟧`.** For any valuation `v : Valuation L Γ₀`
whose restriction to `K⟦Γ⟧` has valuation ring `K⟦Γ≥0⟧`, every family of pairwise intersecting
closed balls in `K⟦Γ⟧` with radii in `Γ₀` has a common point in `K⟦Γ⟧`. -/
theorem exists_mem_nested_balls_valuation {Γ K L Γ₀ α : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field K] [Field L] [Algebra K⟦Γ⟧ L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (hv : ∀ x : K⟦Γ⟧, v (algebraMap K⟦Γ⟧ L x) ≤ 1 ↔ 0 ≤ x.orderTop)
    (a : α → K⟦Γ⟧) (r : α → Γ₀)
    (hcompat : ∀ i j, v (algebraMap K⟦Γ⟧ L (a i - a j)) ≤ max (r i) (r j)) :
    ∃ b : K⟦Γ⟧, ∀ i, v (algebraMap K⟦Γ⟧ L (b - a i)) ≤ r i := by
  let ι : Γ → Γ₀ᵒᵈ := fun g ↦ OrderDual.toDual (v (algebraMap K⟦Γ⟧ L (single g 1)))
  have hv_le_iff : ∀ x y : K⟦Γ⟧,
      v (algebraMap K⟦Γ⟧ L x) ≤ v (algebraMap K⟦Γ⟧ L y) ↔ y.orderTop ≤ x.orderTop := by
    intro x y
    by_cases hy : y = 0
    · subst hy; simp only [map_zero, nonpos_iff_eq_zero, map_eq_zero, orderTop_zero, top_le_iff,
        orderTop_eq_top]
    · have hvy : v (algebraMap K⟦Γ⟧ L y) ≠ 0 := by simp [hy]
      rw [← div_le_one₀ (pos_iff_ne_zero.mpr hvy), ← map_div₀, ← map_div₀, hv (x / y)]
      by_cases hx : x = 0
      · subst hx; simp
      · have hxy : x / y ≠ 0 := div_ne_zero hx hy
        have hord : (x / y).order + y.order = x.order := by
          rw [← order_mul hxy hy, div_mul_cancel₀ _ hy]
        rw [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hy,
          ← order_eq_orderTop_of_ne_zero hxy, ← WithTop.coe_zero, WithTop.coe_le_coe,
          WithTop.coe_le_coe]
        exact ⟨fun h ↦ hord ▸ le_add_of_nonneg_left h, fun h ↦ by
          rw [← hord] at h
          exact le_of_add_le_add_right (a := y.order) (by simpa using h)⟩
  have hι : StrictMono ι := fun g₁ g₂ hlt ↦ by
    change v (algebraMap K⟦Γ⟧ L (single g₂ 1)) < v (algebraMap K⟦Γ⟧ L (single g₁ 1))
    rw [lt_iff_le_and_ne, hv_le_iff, orderTop_single (one_ne_zero : (1 : K) ≠ 0),
      orderTop_single (one_ne_zero : (1 : K) ≠ 0)]
    refine ⟨WithTop.coe_le_coe.mpr hlt.le, fun heq ↦ hlt.ne ?_⟩
    have h1 := (hv_le_iff (single g₁ 1) (single g₂ 1)).mp heq.ge
    rw [orderTop_single (one_ne_zero : (1 : K) ≠ 0),
      orderTop_single (one_ne_zero : (1 : K) ≠ 0), WithTop.coe_le_coe] at h1
    exact le_antisymm hlt.le h1
  have hval_iff : ∀ (x : K⟦Γ⟧) (δ : Γ₀),
      v (algebraMap K⟦Γ⟧ L x) ≤ δ ↔
        ((OrderDual.toDual δ : Γ₀ᵒᵈ) : WithTop Γ₀ᵒᵈ) ≤ WithTop.map ι x.orderTop := by
    intro x δ
    by_cases hx : x = 0
    · subst hx; simp
    · have hveq : v (algebraMap K⟦Γ⟧ L x) = v (algebraMap K⟦Γ⟧ L (single x.order 1)) := by
        apply le_antisymm <;>
          rw [hv_le_iff, orderTop_single (one_ne_zero : (1 : K) ≠ 0),
            order_eq_orderTop_of_ne_zero hx]
      rw [← order_eq_orderTop_of_ne_zero hx, WithTop.map_coe, WithTop.coe_le_coe, hveq]; rfl
  obtain ⟨b, hb⟩ := exists_mem_nested_balls hι a (fun i ↦ OrderDual.toDual (r i)) fun i j ↦
    (hval_iff (a i - a j) (max (r i) (r j))).mp (hcompat i j)
  exact ⟨b, fun i ↦ (hval_iff (b - a i) (r i)).mpr (hb i)⟩

end SphericalCompleteness

/-! ### 2. Valuation-Orthogonal Bases, Defectlessness, and $p$-Closedness -/

section ValuationOrthogonal

variable {F L Γ₀ ι : Type*} [Field F] [Field L] [Algebra F L]
  [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι]

/-- A finite family `w : ι → L` in a valued `F`-field extension `(L, v)` is *valuation-orthogonal*
if `v (c i • w i) ≤ v (∑ j, c j • w j)` for all `c : ι → F` and `i : ι`. -/
def IsValuationOrthogonal (v : Valuation L Γ₀) (w : ι → L) : Prop :=
  ∀ (c : ι → F) (i : ι), v (c i • w i) ≤ v (∑ j, c j • w j)

/-- Definitional unfolding of `IsValuationOrthogonal`. -/
theorem isValuationOrthogonal_def (v : Valuation L Γ₀) (w : ι → L) :
    IsValuationOrthogonal (F := F) v w =
      ∀ (c : ι → F) (i : ι), v (c i • w i) ≤ v (∑ j, c j • w j) := rfl

/-- Characterization of `IsValuationOrthogonal`. -/
@[simp, grind =]
theorem isValuationOrthogonal_iff (v : Valuation L Γ₀) (w : ι → L) :
    IsValuationOrthogonal (F := F) v w ↔
      ∀ (c : ι → F) (i : ι), v (c i • w i) ≤ v (∑ j, c j • w j) := Iff.rfl

/-- Every valuation-orthogonal family of nonzero vectors is linearly independent over `F`. -/
theorem IsValuationOrthogonal.linearIndependent {v : Valuation L Γ₀} {w : ι → L}
    (hw : IsValuationOrthogonal (F := F) v w) (hne : ∀ i, w i ≠ 0) :
    LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hle : v (c i • w i) ≤ 0 := by simpa [hc] using hw c i
  exact (smul_eq_zero.mp (v.zero_iff.mp (le_antisymm hle zero_le))).resolve_right (hne i)

end ValuationOrthogonal

section DefectlessnessAndPClosed

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

/-- Over a field `K` and linearly ordered abelian group `Γ`, the valuation subring
`(HahnSeries.valuation Γ K).valuationSubring` is a Henselian local ring. -/
instance instHenselianLocalRingValuationSubring :
    HenselianLocalRing (HahnSeries.valuation Γ K).valuationSubring :=
  (nonnegSubringRingEquivValuationSubring Γ K).toRingHom.henselianLocalRing_of_surjective
    (nonnegSubringRingEquivValuationSubring Γ K).surjective

section FiniteExtension

variable {L : Type*} [Field L] [Algebra K⟦Γ⟧ L]

private lemma valuation_algebraicExtension_le_one_iff [Algebra.IsAlgebraic K⟦Γ⟧ L] (x : K⟦Γ⟧) :
    ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation
        (algebraMap K⟦Γ⟧ L x) ≤ 1 ↔ 0 ≤ x.orderTop := by
  let O_F := (HahnSeries.valuation Γ K).valuationSubring
  rw [(O_F.algebraicExtension L).valuation_le_one_iff,
    ← ValuationSubring.mem_comap (f := algebraMap K⟦Γ⟧ L), O_F.comap_algebraicExtension,
    mem_valuation_valuationSubring_iff]

private lemma exists_best_approx_of_isValuationOrthogonal [Algebra.IsAlgebraic K⟦Γ⟧ L] :
    ∀ (m : ℕ) (w : Fin m → L),
      IsValuationOrthogonal (F := K⟦Γ⟧)
        ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation w →
      (∀ i, w i ≠ 0) →
      ∀ x : L, ∃ y ∈ Submodule.span K⟦Γ⟧ (Set.range w),
        ∀ z ∈ Submodule.span K⟦Γ⟧ (Set.range w),
          ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation (x - y) ≤
            ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation (x - z)
  | 0, w, _, _, x =>
    ⟨0, zero_mem _, fun z hz ↦ by
      have hbot : Submodule.span K⟦Γ⟧ (Set.range w) = ⊥ := by
        rw [Set.range_eq_empty_iff.mpr inferInstance, Submodule.span_empty]
      rw [hbot, Submodule.mem_bot] at hz; rw [hz]⟩
  | m + 1, w, hw, hne, x => by
    let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
    let v := O_L.valuation
    let w' : Fin m → L := fun i ↦ w i.castSucc
    let u : L := w (Fin.last m)
    have hw' : IsValuationOrthogonal (F := K⟦Γ⟧) v w' := fun c i ↦ by
      let c' : Fin (m + 1) → K⟦Γ⟧ := Fin.snoc c 0
      have hsum : ∑ j : Fin (m + 1), c' j • w j = ∑ j : Fin m, c j • w' j := by
        rw [Fin.sum_univ_castSucc]; simp [c', w']
      simpa [c', w', hsum] using hw c' i.castSucc
    have hvu0 : v u ≠ 0 := by simp [v, u, hne (Fin.last m)]
    let W' := Submodule.span K⟦Γ⟧ (Set.range w')
    let W := Submodule.span K⟦Γ⟧ (Set.range w)
    have hW_decomp : ∀ z ∈ W, ∃ (a : K⟦Γ⟧) (y' : L), y' ∈ W' ∧ z = a • u + y' := fun z hz ↦ by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K⟦Γ⟧).mp hz
      refine ⟨c (Fin.last m), ∑ i : Fin m, c i.castSucc • w' i,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
        by rw [Fin.sum_univ_castSucc, add_comm]⟩
    have horth_u : ∀ (a : K⟦Γ⟧) (y' : L), y' ∈ W' → v (a • u) ≤ v (a • u + y') := fun a y' hy' ↦ by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K⟦Γ⟧).mp hy'
      let c' : Fin (m + 1) → K⟦Γ⟧ := Fin.snoc c a
      have hsum : ∑ j : Fin (m + 1), c' j • w j = a • u + ∑ i : Fin m, c i • w' i := by
        rw [Fin.sum_univ_castSucc, add_comm]; simp [c', w', u]
      simpa [c', u, hsum] using hw c' (Fin.last m)
    choose y_of hy_mem hy_min using fun a : K⟦Γ⟧ ↦
      exists_best_approx_of_isValuationOrthogonal m w' hw' (fun i ↦ hne i.castSucc) (x - a • u)
    let r : K⟦Γ⟧ → O_L.ValueGroup := fun a ↦ v (x - a • u - y_of a) / v u
    have hcompat : ∀ a b : K⟦Γ⟧, v (algebraMap K⟦Γ⟧ L (a - b)) ≤ max (r a) (r b) := fun a b ↦ by
      have hmul : v ((a - b) • u) ≤ max (v (x - a • u - y_of a)) (v (x - b • u - y_of b)) := by
        have hdiff : (a - b) • u + (y_of a - y_of b) =
            (x - b • u - y_of b) - (x - a • u - y_of a) := by rw [sub_smul]; abel
        exact (horth_u (a - b) (y_of a - y_of b) (sub_mem (hy_mem a) (hy_mem b))).trans <| by
          rw [hdiff, max_comm]; exact v.map_sub _ _
      rw [Algebra.smul_def, map_mul] at hmul
      refine ((le_div_iff₀ (pos_iff_ne_zero.mpr hvu0)).mpr hmul).trans ?_
      rcases le_total (v (x - a • u - y_of a)) (v (x - b • u - y_of b)) with hle | hle
      · rw [max_eq_right hle]; exact le_max_right _ _
      · rw [max_eq_left hle]; exact le_max_left _ _
    obtain ⟨a₀, ha₀⟩ := exists_mem_nested_balls_valuation v
      (valuation_algebraicExtension_le_one_iff (Γ := Γ) (K := K) (L := L)) id r hcompat
    have hW'_sub : W' ≤ W := Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩
    refine ⟨a₀ • u + y_of a₀,
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, rfl⟩))
        (hW'_sub (hy_mem a₀)),
      fun z hz ↦ ?_⟩
    obtain ⟨a, y', hy', rfl⟩ := hW_decomp z hz
    have hstep : v ((a₀ - a) • u) ≤ v (x - a • u - y_of a) := by
      rw [Algebra.smul_def, map_mul]; exact (le_div_iff₀ (pos_iff_ne_zero.mpr hvu0)).mp (ha₀ a)
    have hre : x - a₀ • u - y_of a = (x - a • u - y_of a) - (a₀ - a) • u := by rw [sub_smul]; abel
    calc v (x - (a₀ • u + y_of a₀))
        = v (x - a₀ • u - y_of a₀) := by rw [sub_add_eq_sub_sub]
      _ ≤ v (x - a₀ • u - y_of a) := hy_min a₀ (y_of a) (hy_mem a)
      _ ≤ max (v (x - a • u - y_of a)) (v ((a₀ - a) • u)) := hre ▸ v.map_sub _ _
      _ = v (x - a • u - y_of a) := max_eq_left hstep
      _ ≤ v (x - (a • u + y')) := by rw [sub_add_eq_sub_sub]; exact hy_min a y' hy'

private lemma exists_valuationOrthogonal_fin [FiniteDimensional K⟦Γ⟧ L] :
    ∀ k ≤ Module.finrank K⟦Γ⟧ L,
      ∃ w : Fin k → L,
        IsValuationOrthogonal (F := K⟦Γ⟧)
          ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation w ∧
        (∀ i, w i ≠ 0)
  | 0, _ => ⟨Fin.elim0, fun _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | k + 1, hk => by
    let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
    let v := O_L.valuation
    obtain ⟨w, hw, hne⟩ := exists_valuationOrthogonal_fin k (Nat.le_of_succ_le hk)
    let W := Submodule.span K⟦Γ⟧ (Set.range w)
    have hdimW : Module.finrank K⟦Γ⟧ W = k := by
      rw [finrank_span_eq_card (hw.linearIndependent hne), Fintype.card_fin]
    have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
      have heq : k = Module.finrank K⟦Γ⟧ L := by rw [← hdimW, htop, finrank_top]
      omega
    obtain ⟨x, hx⟩ : ∃ x : L, x ∉ W := by
      by_contra! hall; exact hW_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨y, hyW, hymin⟩ := exists_best_approx_of_isValuationOrthogonal k w hw hne x
    let u : L := x - y
    have hu0 : u ≠ 0 := fun h0 ↦ hx (sub_eq_zero.mp h0 ▸ hyW)
    have hu_min : ∀ z ∈ W, v u ≤ v (u + z) := fun z hz ↦ by
      have heq : u + z = x - (y - z) := by dsimp [u]; abel
      rw [heq]; exact hymin (y - z) (sub_mem hyW hz)
    refine ⟨Fin.snoc w u, fun c i ↦ ?_, fun i ↦ Fin.lastCases (by simpa using hu0)
      (fun j ↦ by simpa using hne j) i⟩
    set z : L := ∑ j : Fin k, c j.castSucc • w j
    set a : K⟦Γ⟧ := c (Fin.last k)
    have hzW : z ∈ W := Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hsum : ∑ j : Fin (k + 1), c j • Fin.snoc w u j = z + a • u := by
      rw [Fin.sum_univ_castSucc]; simp [z, a]
    have hau_le : v (a • u) ≤ v (z + a • u) := by
      by_cases ha : a = 0
      · simp [ha]
      · have hre : z + a • u = a • (u + a⁻¹ • z) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul, add_comm]
        rw [hre, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
        exact mul_le_mul_of_nonneg_left (hu_min (a⁻¹ • z) (Submodule.smul_mem _ _ hzW)) zero_le
    rw [hsum]
    refine Fin.lastCases (by simpa [a] using hau_le) (fun j ↦ ?_) i
    simp only [Fin.snoc_castSucc]
    calc v (c j.castSucc • w j)
        ≤ v z := hw (fun l ↦ c l.castSucc) j
      _ = v ((z + a • u) - a • u) := by rw [add_sub_cancel_right]
      _ ≤ max (v (z + a • u)) (v (a • u)) := v.map_sub _ _
      _ = v (z + a • u) := max_eq_left hau_le

/-- **Existence of valuation-orthogonal bases over `K⟦Γ⟧`.** Every finite field extension
`L / K⟦Γ⟧` admits a `K⟦Γ⟧`-basis that is valuation-orthogonal with respect to the unique
Henselian valuation extension `(HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L`. -/
theorem exists_valuationOrthogonal_basis [FiniteDimensional K⟦Γ⟧ L] :
    ∃ b : Module.Basis (Fin (Module.finrank K⟦Γ⟧ L)) K⟦Γ⟧ L,
      IsValuationOrthogonal (F := K⟦Γ⟧)
        ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation b := by
  have : Nonempty (Fin (Module.finrank K⟦Γ⟧ L)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨w, hw, hne⟩ := exists_valuationOrthogonal_fin (Γ := Γ) (K := K) (L := L)
    (Module.finrank K⟦Γ⟧ L) le_rfl
  exact ⟨basisOfLinearIndependentOfCardEqFinrank (hw.linearIndependent hne) (Fintype.card_fin _),
    by simpa using hw⟩

variable (Γ K L) in
/-- The group homomorphism `K⟦Γ⟧ˣ →* O_L.ValueGroupˣ` induced by the unique valuation extension
`O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L`. -/
noncomputable def valueGroupHom [Algebra.IsAlgebraic K⟦Γ⟧ L] :
    K⟦Γ⟧ˣ →* ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).ValueGroupˣ where
  toFun u := Units.mk0
    (((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation
      (algebraMap K⟦Γ⟧ L u)) (by simp)
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

/-- Definitional unfolding of `valueGroupHom`. -/
theorem valueGroupHom_def [Algebra.IsAlgebraic K⟦Γ⟧ L] (u : K⟦Γ⟧ˣ) :
    valueGroupHom Γ K L u =
      Units.mk0
        (((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation
          (algebraMap K⟦Γ⟧ L u)) (by simp) := rfl

/-- Underlying value-group element of `valueGroupHom Γ K L u`. -/
@[simp, grind =]
theorem coe_valueGroupHom_apply [Algebra.IsAlgebraic K⟦Γ⟧ L] (u : K⟦Γ⟧ˣ) :
    (valueGroupHom Γ K L u :
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).ValueGroup) =
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation
        (algebraMap K⟦Γ⟧ L u) := rfl

/-- Every constant series `C c` maps into the unique valuation extension `O_L`. -/
theorem algebraMap_C_mem_algebraicExtension [Algebra.IsAlgebraic K⟦Γ⟧ L] (c : K) :
    algebraMap K⟦Γ⟧ L (C c) ∈
      (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L := by
  let O_F := (HahnSeries.valuation Γ K).valuationSubring
  have hmem : C c ∈ O_F := (mem_valuation_valuationSubring_iff (C c)).mpr (C_mem_nonnegSubring c)
  exact ValuationSubring.mem_comap.mp (O_F.comap_algebraicExtension (L := L) ▸ hmem)

variable (Γ K L) in
/-- The canonical embedding of `K` into the residue field of
`(HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L`. -/
noncomputable def residueFieldHom [Algebra.IsAlgebraic K⟦Γ⟧ L] :
    K →+* IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L) :=
  (IsLocalRing.residue _).comp
    (((algebraMap K⟦Γ⟧ L).comp C).codRestrict
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).toSubring
      (algebraMap_C_mem_algebraicExtension (Γ := Γ) (K := K) (L := L)))

/-- Definitional unfolding of `residueFieldHom`. -/
theorem residueFieldHom_def [Algebra.IsAlgebraic K⟦Γ⟧ L] (c : K) :
    residueFieldHom Γ K L c =
      IsLocalRing.residue ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)
        ⟨algebraMap K⟦Γ⟧ L (C c), algebraMap_C_mem_algebraicExtension c⟩ := rfl

/-- Evaluation of `residueFieldHom Γ K L` on `c : K`. -/
@[simp, grind =]
theorem residueFieldHom_apply [Algebra.IsAlgebraic K⟦Γ⟧ L] (c : K) :
    residueFieldHom Γ K L c =
      IsLocalRing.residue ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)
        ⟨algebraMap K⟦Γ⟧ L (C c), algebraMap_C_mem_algebraicExtension c⟩ := rfl

private lemma residue_algebraMap_of_nonneg [Algebra.IsAlgebraic K⟦Γ⟧ L] {r : K⟦Γ⟧}
    (hr : 0 ≤ r.orderTop) :
    IsLocalRing.residue ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)
      ⟨algebraMap K⟦Γ⟧ L r,
        (((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation_le_one_iff
          _).mp ((valuation_algebraicExtension_le_one_iff (Γ := Γ) (K := K) (L := L) r).mpr hr)⟩ =
      residueFieldHom Γ K L (r.coeff 0) := by
  let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
  rw [residueFieldHom_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    O_L.valuation_lt_one_iff]
  change O_L.valuation (algebraMap K⟦Γ⟧ L r - algebraMap K⟦Γ⟧ L (C (r.coeff 0))) < 1
  rw [← map_sub]
  have hlt : 0 < (r - C (r.coeff 0)).orderTop :=
    mem_posOrderIdeal_iff_orderTop_pos.mp (sub_nonnegC_mem_posOrderIdeal ⟨r, hr⟩)
  refine lt_of_le_of_ne
    ((valuation_algebraicExtension_le_one_iff (Γ := Γ) (K := K) (L := L) _).mpr hlt.le) fun heq ↦ ?_
  have hinv : 0 ≤ ((r - C (r.coeff 0))⁻¹).orderTop :=
    (valuation_algebraicExtension_le_one_iff (Γ := Γ) (K := K) (L := L) _).mp
      (by rw [map_inv₀, map_inv₀, heq, inv_one])
  have hne : r - C (r.coeff 0) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, map_zero] at heq; exact zero_ne_one heq
  exact hlt.ne ((mem_nonnegSubring_and_inv_mem_iff hne).mp ⟨hlt.le, hinv⟩).symm

private lemma valuation_algebraMap_unit_eq_one [Algebra.IsAlgebraic K⟦Γ⟧ L] {x : K⟦Γ⟧}
    (hx : x.orderTop = 0) :
    ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation
      (algebraMap K⟦Γ⟧ L x) = 1 := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  refine le_antisymm
    ((valuation_algebraicExtension_le_one_iff (Γ := Γ) (K := K) (L := L) x).mpr hx.ge) ?_
  have h1 := (valuation_algebraicExtension_le_one_iff (Γ := Γ) (K := K) (L := L) x⁻¹).mpr
    ((mem_nonnegSubring_and_inv_mem_iff hx0).mpr hx).2
  rw [map_inv₀, map_inv₀] at h1
  exact (inv_le_one₀ (pos_iff_ne_zero.mpr (by simp [hx0]))).mp h1

private lemma residue_fiber_finrank_eq [FiniteDimensional K⟦Γ⟧ L]
    [Algebra K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L))]
    (hAlg : algebraMap K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)) =
      residueFieldHom Γ K L)
    (b : Module.Basis (Fin (Module.finrank K⟦Γ⟧ L)) K⟦Γ⟧ L)
    (hb : IsValuationOrthogonal (F := K⟦Γ⟧)
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).valuation b)
    (u : ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).ValueGroupˣ) :
    let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
    let H : Subgroup O_L.ValueGroupˣ := (valueGroupHom Γ K L).range
    let cosetOf : Fin (Module.finrank K⟦Γ⟧ L) → O_L.ValueGroupˣ ⧸ H :=
      fun i ↦ QuotientGroup.mk (Units.mk0 (O_L.valuation (b i)) (by simp [b.ne_zero i]))
    FiniteDimensional K (IsLocalRing.ResidueField O_L) ∧
      Module.finrank K (IsLocalRing.ResidueField O_L) =
        Nat.card {i : Fin (Module.finrank K⟦Γ⟧ L) // cosetOf i = QuotientGroup.mk u} := by
  classical
  let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
  let v := O_L.valuation
  let H : Subgroup O_L.ValueGroupˣ := (valueGroupHom Γ K L).range
  let n := Module.finrank K⟦Γ⟧ L
  let cosetOf : Fin n → O_L.ValueGroupˣ ⧸ H :=
    fun i ↦ QuotientGroup.mk (Units.mk0 (v (b i)) (by simp [v, b.ne_zero i]))
  obtain ⟨t, ht_val⟩ := O_L.valuation_surjective (u : O_L.ValueGroup)
  have ht0 : t ≠ 0 := fun h0 ↦ u.ne_zero (ht_val.symm.trans (by simp [h0]))
  have hvt0 : v t ≠ 0 := by simp [v, ht0]
  let S := {i : Fin n // cosetOf i = QuotientGroup.mk u}
  have hex_a : ∀ i : S, ∃ a : K⟦Γ⟧ˣ, v ((a : K⟦Γ⟧) • b i.val) = v t := fun i ↦ by
    obtain ⟨a, ha⟩ := QuotientGroup.eq.mp i.property
    have hval : v (algebraMap K⟦Γ⟧ L a) = (v (b i.val))⁻¹ * v t := by
      simpa [ht_val, v] using congrArg Units.val ha
    exact ⟨a, by rw [Algebra.smul_def, map_mul, hval, mul_right_comm,
      inv_mul_cancel₀ (by simp [v, b.ne_zero i.val]), one_mul]⟩
  choose a ha using hex_a
  let e_ring : S → O_L := fun i ↦ ⟨t⁻¹ * ((a i : K⟦Γ⟧) • b i.val),
    (O_L.valuation_le_one_iff _).mp (by
      change v (t⁻¹ * ((a i : K⟦Γ⟧) • b i.val)) ≤ 1
      rw [map_mul, map_inv₀, ha i, inv_mul_cancel₀ hvt0])⟩
  let e_res : S → IsLocalRing.ResidueField O_L := fun i ↦ IsLocalRing.residue O_L (e_ring i)
  have hli : LinearIndependent K e_res := by
    rw [Fintype.linearIndependent_iff]; intro r hr i
    have hsum_res : IsLocalRing.residue O_L
        (∑ j : S, ⟨algebraMap K⟦Γ⟧ L (C (r j)), algebraMap_C_mem_algebraicExtension (r j)⟩ *
          e_ring j) = 0 := by
      rw [map_sum]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hr
      rw [map_mul, ← residueFieldHom_apply, ← hAlg, Algebra.smul_def]
    rw [IsLocalRing.residue_eq_zero_iff, O_L.valuation_lt_one_iff] at hsum_res
    have hcoe_sum : ((∑ j : S, ⟨algebraMap K⟦Γ⟧ L (C (r j)),
        algebraMap_C_mem_algebraicExtension (r j)⟩ * e_ring j : O_L) : L) =
        t⁻¹ * ∑ j : S, (C (r j) * (a j : K⟦Γ⟧)) • b j.val := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change algebraMap K⟦Γ⟧ L (C (r j)) * (t⁻¹ * ((a j : K⟦Γ⟧) • b j.val)) = _
      rw [mul_smul, Algebra.smul_def, Algebra.smul_def]; ring
    rw [hcoe_sum, map_mul, map_inv₀] at hsum_res
    have hlt_t : v (∑ j : S, (C (r j) * (a j : K⟦Γ⟧)) • b j.val) < v t := by
      have hmul := mul_lt_mul_of_pos_left hsum_res (pos_iff_ne_zero.mpr hvt0)
      rwa [← mul_assoc, mul_inv_cancel₀ hvt0, one_mul, mul_one] at hmul
    let c : Fin n → K⟦Γ⟧ := fun j ↦
      if hj : cosetOf j = QuotientGroup.mk u then C (r ⟨j, hj⟩) * (a ⟨j, hj⟩ : K⟦Γ⟧) else 0
    have hsum_full : ∑ j : Fin n, c j • b j = ∑ j : S, (C (r j) * (a j : K⟦Γ⟧)) • b j.val := by
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin n ↦ cosetOf j = QuotientGroup.mk u)]
      · exact Finset.sum_bij' (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun j _ ↦ j.val)
          (fun _ _ ↦ Finset.mem_univ _)
              (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun j hj ↦ by simp [c, (Finset.mem_filter.mp hj).2])
      · intro j _ hne_j; by_contra hnot; exact hne_j (by simp [c, hnot])
    have hle_i : v ((C (r i) * (a i : K⟦Γ⟧)) • b i.val) < v t := by
      have h1 := hb c i.val
      rw [hsum_full, show c i.val = C (r i) * (a i : K⟦Γ⟧) by simp [c, i.property]] at h1
      exact h1.trans_lt hlt_t
    rw [mul_smul, Algebra.smul_def, map_mul, ha i] at hle_i
    by_contra hri
    have hCr1 : v (algebraMap K⟦Γ⟧ L (C (r i))) = 1 :=
      valuation_algebraMap_unit_eq_one (orderTop_single hri)
    rw [hCr1, one_mul] at hle_i
    exact lt_irrefl _ hle_i
  have hspan : ⊤ ≤ Submodule.span K (Set.range e_res) := by
    intro zbar _; obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective zbar
    set c := b.repr (t * (z : L))
    have htz : ∑ j : Fin n, c j • b j = t * (z : L) := b.sum_repr (t * (z : L))
    have hle_t : ∀ j : Fin n, v (c j • b j) ≤ v t := fun j ↦
      (htz ▸ hb c j).trans (by
        rw [map_mul]; exact mul_le_of_le_one_right zero_le
            ((O_L.valuation_le_one_iff _).mpr z.property))
    have hlt_out : ∀ j : Fin n, cosetOf j ≠ QuotientGroup.mk u → v (c j • b j) < v t := fun j hj ↦
      lt_of_le_of_ne (hle_t j) fun heq ↦ hj <| by
        have hcj0 : c j ≠ 0 := fun h0 ↦ hvt0 (heq.symm.trans (by simp [h0]))
        refine QuotientGroup.eq.mpr ⟨Units.mk0 (c j) hcj0, Units.ext ?_⟩
        change v (algebraMap K⟦Γ⟧ L (c j)) = (v (b j))⁻¹ * (u : O_L.ValueGroup)
        rw [← ht_val, ← heq, Algebra.smul_def, map_mul, mul_comm (v (b j))⁻¹,
          mul_inv_cancel_right₀ (by simp [v, b.ne_zero j])]
    have hdiv_nonneg : ∀ i : S, 0 ≤ (c i.val / (a i : K⟦Γ⟧)).orderTop := fun i ↦ by
      rw [← valuation_algebraicExtension_le_one_iff (Γ := Γ) (K := K) (L := L), map_div₀, map_div₀]
      refine div_le_one_of_le₀ ?_ zero_le
      have h1 : v (algebraMap K⟦Γ⟧ L (c i.val)) * v (b i.val) ≤
          v (algebraMap K⟦Γ⟧ L (a i : K⟦Γ⟧)) * v (b i.val) := by
        have h2 := hle_t i.val
        rw [← ha i, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul] at h2
        exact h2
      exact le_of_mul_le_mul_right h1 (pos_iff_ne_zero.mpr (by simp [v, b.ne_zero i.val]))
    let r_series : S → K⟦Γ⟧ := fun i ↦ c i.val / (a i : K⟦Γ⟧)
    let r_ring : S → O_L := fun i ↦ ⟨algebraMap K⟦Γ⟧ L (r_series i),
      (O_L.valuation_le_one_iff _).mp
        ((valuation_algebraicExtension_le_one_iff (Γ := Γ) (K := K) (L := L) _).mpr
          (hdiv_nonneg i))⟩
    have hdiff_lt : v ((z : L) - ∑ i : S, (r_ring i : L) * (e_ring i : L)) < 1 := by
      have hmatch : ∑ i : S, (r_ring i : L) * (e_ring i : L) =
          t⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ cosetOf j = QuotientGroup.mk u),
            c j • b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij' (fun i _ ↦ i.val) (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun i _ ↦ ?_
        change algebraMap K⟦Γ⟧ L (c i.val / (a i : K⟦Γ⟧)) * (t⁻¹ * ((a i : K⟦Γ⟧) • b i.val)) =
          t⁻¹ * (c i.val • b i.val)
        rw [Algebra.smul_def, Algebra.smul_def, map_div₀]
        have ha0 : algebraMap K⟦Γ⟧ L (a i : K⟦Γ⟧) ≠ 0 := by simp
        field_simp [ha0]
      have hdiff_eq : (z : L) - ∑ i : S, (r_ring i : L) * (e_ring i : L) =
          t⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ cosetOf j = QuotientGroup.mk u),
            c j • b j := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun j : Fin n ↦ cosetOf j = QuotientGroup.mk u) (f := fun j ↦ c j • b j)).symm
        have hz_eq : (z : L) = t⁻¹ * (t * (z : L)) := by
          rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
        rw [hmatch, hz_eq, ← htz, hsplit, mul_add, add_sub_cancel_left]
      rw [hdiff_eq, map_mul, map_inv₀]
      have hsum_lt : v (∑ j ∈ Finset.univ.filter
          (fun j : Fin n ↦ ¬ cosetOf j = QuotientGroup.mk u), c j • b j) < v t :=
        Valuation.map_sum_lt v hvt0 fun j hj ↦ hlt_out j (Finset.mem_filter.mp hj).2
      have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr (pos_iff_ne_zero.mpr hvt0))
      rwa [inv_mul_cancel₀ hvt0] at hmul
    have hres_eq : IsLocalRing.residue O_L z = ∑ i : S, (r_series i).coeff 0 • e_res i := by
      rw [← sub_eq_zero]
      have hsum_eq : ∑ i : S, (r_series i).coeff 0 • e_res i =
          IsLocalRing.residue O_L (∑ i : S, r_ring i * e_ring i) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, Algebra.smul_def, hAlg, ← residue_algebraMap_of_nonneg (hdiv_nonneg i)]
      rw [hsum_eq, ← map_sub, IsLocalRing.residue_eq_zero_iff, O_L.valuation_lt_one_iff]
      simpa [AddSubmonoidClass.coe_finsetSum] using hdiff_lt
    rw [hres_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b_res : Module.Basis S K (IsLocalRing.ResidueField O_L) := Module.Basis.mk hli hspan
  exact ⟨Module.Finite.of_basis b_res, by
    rw [Module.finrank_eq_card_basis b_res, Nat.card_eq_fintype_card]⟩

private lemma ostrowski_kaplansky_core [FiniteDimensional K⟦Γ⟧ L]
    [Algebra K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L))]
    (hAlg : algebraMap K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)) =
      residueFieldHom Γ K L) :
    Finite (((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L).ValueGroupˣ ⧸
      (valueGroupHom Γ K L).range) ∧
    FiniteDimensional K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)) ∧
    Module.finrank K⟦Γ⟧ L =
      Module.finrank K (IsLocalRing.ResidueField
        ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)) *
        (valueGroupHom Γ K L).range.index := by
  classical
  let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
  let v := O_L.valuation
  let H : Subgroup O_L.ValueGroupˣ := (valueGroupHom Γ K L).range
  let Q := O_L.ValueGroupˣ ⧸ H
  let n := Module.finrank K⟦Γ⟧ L
  obtain ⟨b, hb⟩ := exists_valuationOrthogonal_basis (Γ := Γ) (K := K) (L := L)
  let cosetOf : Fin n → Q :=
    fun i ↦ QuotientGroup.mk (Units.mk0 (v (b i)) (by simp [v, b.ne_zero i]))
  have hsurj : Function.Surjective cosetOf := by
    intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx_val⟩ := O_L.valuation_surjective (u : O_L.ValueGroup)
    have hx0 : x ≠ 0 := fun h0 ↦ u.ne_zero (hx_val.symm.trans (by simp [h0]))
    have hx_sum : ∑ i : Fin n, b.repr x i • b i = x := b.sum_repr x
    have hnon : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hx_sum; exact hx0 hx_sum.symm
    obtain ⟨i, -, himax⟩ :=
      Finset.univ.exists_max_image (fun j : Fin n ↦ v (b.repr x j • b j)) hnon
    have hveq : v x = v (b.repr x i • b i) := by
      refine le_antisymm ?_ ((hb (b.repr x) i).trans_eq (congrArg v hx_sum))
      calc v x = v (∑ j, b.repr x j • b j) := congrArg v hx_sum.symm
        _ ≤ v (b.repr x i • b i) := v.map_sum_le fun j _ ↦ himax j (Finset.mem_univ j)
    have hci : b.repr x i ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul, map_zero] at hveq; exact u.ne_zero (hx_val.symm.trans hveq)
    refine ⟨i, QuotientGroup.eq.mpr ⟨Units.mk0 (b.repr x i) hci, Units.ext ?_⟩⟩
    change v (algebraMap K⟦Γ⟧ L (b.repr x i)) = (v (b i))⁻¹ * (u : O_L.ValueGroup)
    rw [← hx_val, hveq, Algebra.smul_def, map_mul, mul_comm (v (b i))⁻¹,
      mul_inv_cancel_right₀ (by simp [v, b.ne_zero i])]
  have hQ_fin : Finite Q := Finite.of_surjective cosetOf hsurj
  cases nonempty_fintype Q
  have hfiber : ∀ q : Q, FiniteDimensional K (IsLocalRing.ResidueField O_L) ∧
      Module.finrank K (IsLocalRing.ResidueField O_L) =
        Fintype.card {i : Fin n // cosetOf i = q} := fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    have h := residue_fiber_finrank_eq hAlg b hb u
    exact ⟨h.1, h.2.trans (Nat.card_eq_fintype_card)⟩
  refine ⟨hQ_fin, (hfiber 1).1, ?_⟩
  have hcard : n = ∑ q : Q, Fintype.card {i : Fin n // cosetOf i = q} := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using
      (Fintype.card_congr (Equiv.sigmaFiberEquiv cosetOf)).symm
  have hsum : ∑ q : Q, Fintype.card {i : Fin n // cosetOf i = q} =
      Fintype.card Q * Module.finrank K (IsLocalRing.ResidueField O_L) := by
    rw [Finset.sum_congr rfl fun q _ ↦ (hfiber q).2.symm, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [show Module.finrank K⟦Γ⟧ L = n from rfl, hcard, hsum, mul_comm, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card]

/-- **Ostrowski--Kaplansky--Schilling defectlessness for Hahn series fields.** For any finite field
extension `L / K⟦Γ⟧` (in any characteristic, without separability assumptions),
`Module.finrank K⟦Γ⟧ L = Module.finrank K (IsLocalRing.ResidueField O_L) * e`. -/
theorem finrank_eq_residue_mul_ramification [FiniteDimensional K⟦Γ⟧ L]
    [Algebra K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L))]
    (hAlg : algebraMap K (IsLocalRing.ResidueField
      ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)) =
      residueFieldHom Γ K L) :
    Module.finrank K⟦Γ⟧ L =
      Module.finrank K (IsLocalRing.ResidueField
        ((HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L)) *
        (valueGroupHom Γ K L).range.index :=
  (ostrowski_kaplansky_core hAlg).2.2

/-- **Prime-power ramification index over prime-to-$p$ divisible value groups.** If `p` is prime
and `Γ` is prime-to-$p$ divisible, then `(valueGroupHom Γ K L).range.index` is a power of `p`. -/
theorem exists_ramification_eq_pow {p : ℕ} [hp : Fact p.Prime] [FiniteDimensional K⟦Γ⟧ L]
    (hΓ : ∀ n : ℕ, n.Coprime p → ∀ g : Γ, ∃ h : Γ, n • h = g) :
    ∃ k : ℕ, (valueGroupHom Γ K L).range.index = p ^ k := by
  let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
  let H : Subgroup O_L.ValueGroupˣ := (valueGroupHom Γ K L).range
  let _ : Algebra K (IsLocalRing.ResidueField O_L) := RingHom.toAlgebra (residueFieldHom Γ K L)
  have hQ_fin : Finite (O_L.ValueGroupˣ ⧸ H) := (ostrowski_kaplansky_core rfl).1
  have hroot : ∀ {q : ℕ}, q.Coprime p → ∀ y ∈ H, ∃ z ∈ H, z ^ q = y := by
    rintro q hq y ⟨u, rfl⟩
    obtain ⟨h, hh⟩ := hΓ q hq (u : K⟦Γ⟧).order
    let v : K⟦Γ⟧ˣ := Units.mk0 (single h (1 : K)) (single_ne_zero one_ne_zero)
    refine ⟨valueGroupHom Γ K L v, ⟨v, rfl⟩, Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, coe_valueGroupHom_apply, ← map_pow, v, Units.val_mk0,
      single_pow, hh, one_pow]
    have hunit : O_L.valuation (algebraMap K⟦Γ⟧ L
        ((unitPart (u : K⟦Γ⟧) : nonnegSubring Γ K) : K⟦Γ⟧)) = 1 :=
      valuation_algebraMap_unit_eq_one (orderTop_unitPart (u : K⟦Γ⟧))
    rw [← mul_one (O_L.valuation _), ← hunit, ← map_mul, ← map_mul,
      single_order_mul_unitPart u.ne_zero]
  have hprime_eq : ∀ q : ℕ, q.Prime → q ∣ H.index → q = p := by
    intro q hq hqdvd; by_contra hqp
    have hcop : q.Coprime p := hq.coprime_iff_not_dvd.mpr fun hdvd ↦
      hqp ((hp.out.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one)
    have : Fact q.Prime := ⟨hq⟩
    rw [Subgroup.index_eq_card] at hqdvd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := O_L.ValueGroupˣ ⧸ H) q hqdvd
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    have hxpow : x ^ q ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hg, pow_orderOf_eq_one]
    have hx_not : x ∉ H := fun hxH ↦ by
      rw [(QuotientGroup.eq_one_iff x).mpr hxH, orderOf_one] at hg; exact hq.ne_one hg.symm
    obtain ⟨z, hzH, hzq⟩ := hroot hcop (x ^ q) hxpow
    have hquot : ((x * z⁻¹ : O_L.ValueGroupˣ) : O_L.ValueGroup) ^ q = 1 := by
      have hp1 : (x * z⁻¹) ^ q = 1 := by rw [mul_pow, inv_pow, hzq, mul_inv_cancel]
      simpa using congrArg Units.val hp1
    exact hx_not (mul_inv_eq_one.mp (Units.ext ((pow_eq_one_iff_left hq.ne_zero).mp hquot)) ▸ hzH)
  suffices ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = p) → ∃ k : ℕ, m = p ^ k from
    this H.index (by rw [Subgroup.index_eq_card]; exact Nat.card_pos) hprime_eq
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hpr
    rcases eq_or_ne m 1 with rfl | hm1
    · exact ⟨0, by simp⟩
    · have hmin : m.minFac = p := hpr m.minFac (Nat.minFac_prime hm1) (Nat.minFac_dvd m)
      obtain ⟨m', hm'⟩ := hmin ▸ Nat.minFac_dvd m
      have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ hm.ne' (by simp [hm', h0])
      obtain ⟨k, hk⟩ := ih m' (hm' ▸ lt_mul_of_one_lt_left hm'_pos hp.out.one_lt) hm'_pos
        fun q hq hqm' ↦ hpr q hq (hm' ▸ dvd_mul_of_dvd_right hqm' p)
      exact ⟨k + 1, by rw [hm', hk, pow_succ']⟩

end FiniteExtension

/-- **Permanence of $p$-closedness for Hahn series fields.** If `p` is prime, `K` is $p$-closed,
and `Γ` is prime-to-$p$ divisible, then `K⟦Γ⟧` is $p$-closed (in all characteristics, without
separability assumptions). -/
theorem isPClosed_hahnSeries {p : ℕ} [Fact p.Prime] (hK : Field.IsPClosed p K)
    (hΓ : ∀ n : ℕ, n.Coprime p → ∀ g : Γ, ∃ h : Γ, n • h = g) :
    Field.IsPClosed p K⟦Γ⟧ := by
  rw [Field.isPClosed_iff_forall_finiteDimensional]
  intro L _ _ _
  let O_L := (HahnSeries.valuation Γ K).valuationSubring.algebraicExtension L
  let _ : Algebra K (IsLocalRing.ResidueField O_L) := RingHom.toAlgebra (residueFieldHom Γ K L)
  have hcore := ostrowski_kaplansky_core (Γ := Γ) (K := K) (L := L) rfl
  have : FiniteDimensional K (IsLocalRing.ResidueField O_L) := hcore.2.1
  obtain ⟨a, ha⟩ := hK.exists_finrank_eq_pow (IsLocalRing.ResidueField O_L)
  obtain ⟨b, hb⟩ := exists_ramification_eq_pow (Γ := Γ) (K := K) (L := L) hΓ
  exact ⟨a + b, by rw [hcore.2.2, ha, hb, ← pow_add]⟩

end DefectlessnessAndPClosed

/-! ### 3. Prime-Localized Rational Group `ℤ_{(p)}` and Lexicographic Product `Γ_{p, n}` -/

section LocalizedValueGroup

/-- The subring `ℤ_{(p)} ⊆ ℚ` of rational numbers whose reduced denominator is coprime to `p`. -/
def PrimeLocalizedRat (p : ℕ) : Subring ℚ where
  carrier := {q : ℚ | q.den.Coprime p}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := Nat.Coprime.of_dvd_left (Rat.add_den_dvd a b) (ha.mul_left hb)
  neg_mem' {a} ha := by simpa [Rat.neg_den] using ha
  mul_mem' {a b} ha hb := Nat.Coprime.of_dvd_left (Rat.mul_den_dvd a b) (ha.mul_left hb)

/-- Carrier-set unfolding of `PrimeLocalizedRat p`. -/
theorem primeLocalizedRat_def (p : ℕ) :
    (PrimeLocalizedRat p : Set ℚ) = {q : ℚ | q.den.Coprime p} := rfl

/-- Membership characterization for `PrimeLocalizedRat p`. -/
@[simp, grind =]
theorem mem_primeLocalizedRat_iff {p : ℕ} {q : ℚ} :
    q ∈ PrimeLocalizedRat p ↔ q.den.Coprime p := Iff.rfl

/-- For prime `p`, the additive group `PrimeLocalizedRat p` is prime-to-$p$ divisible. -/
theorem exists_nsmul_eq_primeLocalizedRat {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : n.Coprime p)
    (g : PrimeLocalizedRat p) : ∃ h : PrimeLocalizedRat p, n • h = g := by
  have hn0 : n ≠ 0 := fun h0 ↦ hp.out.ne_one (by simpa [h0] using hn)
  have hinv_den : ((n : ℚ)⁻¹).den = n := by
    rw [Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr hn0)]; simp
  have hmem : (g : ℚ) * (n : ℚ)⁻¹ ∈ PrimeLocalizedRat p := by
    rw [mem_primeLocalizedRat_iff]
    refine Nat.Coprime.of_dvd_left (Rat.mul_den_dvd (g : ℚ) (n : ℚ)⁻¹) ?_
    rw [hinv_den]; exact g.property.mul_left hn
  refine ⟨⟨(g : ℚ) * (n : ℚ)⁻¹, hmem⟩, Subtype.ext ?_⟩
  change (n : ℚ) * ((g : ℚ) * (n : ℚ)⁻¹) = (g : ℚ)
  rw [mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), mul_one]

/-- For prime `p`, `1` is not divisible by `p` in `PrimeLocalizedRat p`. -/
theorem not_exists_nsmul_eq_one_primeLocalizedRat {p : ℕ} [hp : Fact p.Prime] :
    ¬ ∃ g : PrimeLocalizedRat p, p • g = 1 := by
  rintro ⟨g, hg⟩
  have hq : (p : ℚ) * (g : ℚ) = 1 := by simpa using congrArg Subtype.val hg
  have hden : (g : ℚ).den = p := by
    rw [eq_inv_of_mul_eq_one_right hq, Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    simp
  have hg2 : (g : ℚ).den.Coprime p := g.property
  rw [hden, Nat.coprime_self] at hg2
  exact hp.out.ne_one hg2

/-- The lexicographic product `Γ_{p, n} = Lex (Fin n → ℤ_{(p)})`, carrying `AddCommGroup`,
`LinearOrder`, and `IsOrderedAddMonoid`. -/
abbrev LexLocalizedGroup (p n : ℕ) : Type := Lex (Fin n → PrimeLocalizedRat p)

/-- The `i`-th standard basis vector `ε_i` in `LexLocalizedGroup p n`. -/
def lexLocalizedBasis (p n : ℕ) (i : Fin n) : LexLocalizedGroup p n := toLex (Pi.single i 1)

/-- Definitional unfolding of `lexLocalizedBasis`. -/
theorem lexLocalizedBasis_def (p n : ℕ) (i : Fin n) :
    lexLocalizedBasis p n i = toLex (Pi.single i 1) := rfl

/-- Underlying tuple of `lexLocalizedBasis p n i`. -/
@[simp, grind =]
theorem ofLex_lexLocalizedBasis (p n : ℕ) (i : Fin n) :
    ofLex (lexLocalizedBasis p n i) = Pi.single i 1 := rfl

/-- For prime `p`, `LexLocalizedGroup p n` is prime-to-$p$ divisible. -/
theorem exists_nsmul_eq_lexLocalizedGroup {p n : ℕ} [Fact p.Prime] {m : ℕ} (hm : m.Coprime p)
    (g : LexLocalizedGroup p n) : ∃ h : LexLocalizedGroup p n, m • h = g := by
  choose c hc using fun i : Fin n ↦ exists_nsmul_eq_primeLocalizedRat hm (ofLex g i)
  exact ⟨toLex c, ofLex.injective (funext hc)⟩

/-- Distinct standard basis vectors `ε_i ≠ ε_j` of `LexLocalizedGroup p n` lie in distinct cosets
modulo `p • LexLocalizedGroup p n`. -/
theorem not_exists_sub_eq_nsmul_lexLocalizedBasis {p n : ℕ} [Fact p.Prime] {i j : Fin n}
    (hij : i ≠ j) :
    ¬ ∃ g : LexLocalizedGroup p n, lexLocalizedBasis p n i - lexLocalizedBasis p n j = p • g := by
  rintro ⟨g, hg⟩
  have hi := congrFun (congrArg ofLex hg) i
  simp only [ofLex_sub, ofLex_lexLocalizedBasis, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hij, sub_zero] at hi
  exact not_exists_nsmul_eq_one_primeLocalizedRat (p := p) ⟨ofLex g i, hi.symm⟩

/-- **Permanence of $p$-closedness for `K⟦Γ_{p, n}⟧`.** If `K` is $p$-closed, then
`K⟦LexLocalizedGroup p n⟧` is $p$-closed. -/
theorem isPClosed_hahnSeries_lexLocalizedGroup {p n : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (hK : Field.IsPClosed p K) : Field.IsPClosed p K⟦LexLocalizedGroup p n⟧ :=
  isPClosed_hahnSeries hK fun _ hm ↦ exists_nsmul_eq_lexLocalizedGroup hm

end LocalizedValueGroup

/-! ### 4. Coefficientwise Involution, Base-Change Isomorphism, and Tignol's Anisotropy Theorem -/

section StarStructure

section AddMonoid

variable {Γ R : Type*} [PartialOrder Γ] [AddMonoid R] [StarAddMonoid R]

/-- Coefficientwise `Star` involution on `R⟦Γ⟧`. -/
instance instStarHahnSeries : Star R⟦Γ⟧ where
  star x := ⟨fun g ↦ star (x.coeff g),
    x.isPWO_support.mono fun g hg ↦ by simpa [Function.mem_support, star_eq_zero] using hg⟩

/-- Evaluation of `(star x).coeff g` on `R⟦Γ⟧`. -/
@[simp, grind =]
theorem coeff_star (x : R⟦Γ⟧) (g : Γ) : (star x).coeff g = star (x.coeff g) := rfl

/-- The support of `star x` equals the support of `x`. -/
@[simp]
theorem support_star (x : R⟦Γ⟧) : (star x).support = x.support := by
  ext g; simp [mem_support, star_eq_zero]

/-- `star` on monomials acts on the coefficient. -/
@[simp]
theorem star_single (g : Γ) (r : R) : star (single g r) = single g (star r) := by
  ext h; by_cases hh : h = g <;> simp [hh]

/-- Coefficientwise `InvolutiveStar` on `R⟦Γ⟧`. -/
instance instInvolutiveStarHahnSeries : InvolutiveStar R⟦Γ⟧ where
  star_involutive x := by ext g; simp

/-- Coefficientwise `StarAddMonoid` on `R⟦Γ⟧`. -/
instance instStarAddMonoidHahnSeries : StarAddMonoid R⟦Γ⟧ where
  star_add x y := by ext g; simp

end AddMonoid

section OrderStar

variable {Γ R : Type*} [LinearOrder Γ] [AddMonoid R] [StarAddMonoid R]

/-- **$\sigma$-invariance of `orderTop`.** The coefficientwise involution preserves `orderTop`. -/
@[simp]
theorem orderTop_star (x : R⟦Γ⟧) : (star x).orderTop = x.orderTop := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hsx : star x ≠ 0 := by simpa [star_eq_zero] using hx
    rw [orderTop_of_ne_zero hsx, orderTop_of_ne_zero hx, WithTop.coe_eq_coe]
    exact le_antisymm (Set.IsWF.min_le_min_of_subset (support_star x).ge)
      (Set.IsWF.min_le_min_of_subset (support_star x).le)

/-- The coefficientwise involution preserves `order`. -/
@[simp]
theorem order_star [Zero Γ] (x : R⟦Γ⟧) : (star x).order = x.order := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hsx : star x ≠ 0 := by simpa [star_eq_zero] using hx
    exact WithTop.coe_injective (by
      rw [order_eq_orderTop_of_ne_zero hsx, order_eq_orderTop_of_ne_zero hx, orderTop_star])

/-- The leading coefficient of `star x` is `star x.leadingCoeff`. -/
@[simp]
theorem leadingCoeff_star [Zero Γ] (x : R⟦Γ⟧) : (star x).leadingCoeff = star x.leadingCoeff := by
  simp [leadingCoeff_eq]

end OrderStar

section StarRingAndModule

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- Coefficientwise `StarRing` on `R⟦Γ⟧`. -/
instance instStarRingHahnSeries [NonUnitalNonAssocSemiring R] [StarRing R] : StarRing R⟦Γ⟧ where
  star_add := star_add
  star_mul x y := by
    ext g; simp only [coeff_star, coeff_mul, star_sum, star_mul]
    exact Finset.sum_equiv (Equiv.prodComm Γ Γ)
      (fun ij ↦ by simp [Finset.mem_antidiagonal, add_comm]; tauto) (fun _ _ ↦ rfl)

/-- Coefficientwise `StarModule` on `R⟦Γ⟧` over a commutative star semiring `K`. -/
instance instStarModuleHahnSeries {K : Type*} [CommSemiring K] [StarRing K] [AddCommMonoid R]
    [StarAddMonoid R] [Module K R] [StarModule K R] : StarModule K R⟦Γ⟧ where
  star_smul k x := by ext g; simp

end StarRingAndModule

end StarStructure

section BaseChange

/-- `K`, `K⟦Γ⟧`, and `D⟦Γ⟧` form a scalar tower under `HahnSeries.coefficientAlgebra`. -/
theorem isScalarTower_coefficientAlgebra {Γ K D : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [CommSemiring K] [Semiring D] [Algebra K D] :
    letI := coefficientAlgebra Γ K D
    IsScalarTower K K⟦Γ⟧ D⟦Γ⟧ := by
  let := coefficientAlgebra Γ K D
  refine IsScalarTower.of_algebraMap_eq fun k ↦ ?_
  ext g
  simp only [algebraMap_coefficientAlgebra, coeff_mapRingHom, HahnSeries.algebraMap_apply, C_apply]
  by_cases hg : g = 0 <;> simp [hg]

section TensorProductEquiv

variable {Γ K D : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [Field K] [Ring D] [Algebra K D]

variable (Γ K D) in
/-- The canonical `K⟦Γ⟧`-algebra homomorphism `K⟦Γ⟧ ⊗[K] D →ₐ[K⟦Γ⟧] D⟦Γ⟧`. -/
noncomputable def tensorProductAlgHom :
    letI := coefficientAlgebra Γ K D
    K⟦Γ⟧ ⊗[K] D →ₐ[K⟦Γ⟧] D⟦Γ⟧ :=
  letI := coefficientAlgebra Γ K D
  letI := isScalarTower_coefficientAlgebra (Γ := Γ) (K := K) (D := D)
  Algebra.TensorProduct.lift (Algebra.ofId K⟦Γ⟧ D⟦Γ⟧)
    { toRingHom := C, commutes' := fun _ ↦ rfl }
    (fun f d ↦ Algebra.commutes f (C d))

/-- Evaluation of `tensorProductAlgHom Γ K D` on pure tensors. -/
@[simp, grind =]
theorem tensorProductAlgHom_tmul (f : K⟦Γ⟧) (d : D) :
    tensorProductAlgHom Γ K D (f ⊗ₜ[K] d) = mapRingHom (algebraMap K D) f * C d := rfl

/-- Coefficientwise formula for `tensorProductAlgHom Γ K D` on pure tensors. -/
theorem coeff_tensorProductAlgHom_tmul (f : K⟦Γ⟧) (d : D) (g : Γ) :
    (tensorProductAlgHom Γ K D (f ⊗ₜ[K] d)).coeff g = f.coeff g • d := by
  rw [tensorProductAlgHom_tmul, C_apply, coeff_mul_single_zero, coeff_mapRingHom, Algebra.smul_def]

variable [Module.Finite K D]

/-- `tensorProductAlgHom Γ K D` is bijective whenever `D` is finite-dimensional over `K`. -/
theorem tensorProductAlgHom_bijective : Function.Bijective (tensorProductAlgHom Γ K D) := by
  let b := Module.finBasis K D
  let coord : Fin (Module.finrank K D) → D⟦Γ⟧ → K⟦Γ⟧ := fun i x ↦
    ⟨fun g ↦ b.repr (x.coeff g) i, x.isPWO_support.mono fun g hg h0 ↦ hg (by simp [h0])⟩
  let invFun : D⟦Γ⟧ → K⟦Γ⟧ ⊗[K] D := fun x ↦ ∑ i, coord i x ⊗ₜ[K] b i
  have hinv_add : ∀ x y : D⟦Γ⟧, invFun (x + y) = invFun x + invFun y := fun x y ↦ by
    simp only [invFun, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show coord i (x + y) = coord i x + coord i y by ext g; simp [coord], TensorProduct.add_tmul]
  refine Function.bijective_iff_has_inverse.mpr ⟨invFun, ?_, fun z ↦ ?_⟩
  · intro w
    induction w using TensorProduct.inductionOn with
    | tmul f d =>
      have hcoord : ∀ i, coord i (tensorProductAlgHom Γ K D (f ⊗ₜ[K] d)) = b.repr d i • f :=
        fun i ↦ by
          ext g
          simp only [coord, coeff_tensorProductAlgHom_tmul, coeff_smul, smul_eq_mul, map_smul,
            smul_apply, mul_comm]
      simp only [invFun, hcoord]
      calc ∑ i, (b.repr d i • f) ⊗ₜ[K] b i
          = ∑ i, f ⊗ₜ[K] (b.repr d i • b i) :=
            Finset.sum_congr rfl fun i _ ↦ TensorProduct.smul_tmul _ _ _
        _ = f ⊗ₜ[K] d := by rw [← TensorProduct.tmul_sum, b.sum_repr]
    | add w₁ w₂ ih₁ ih₂ => rw [map_add, hinv_add, ih₁, ih₂]
  · ext g; simp only [invFun, map_sum, coeff_sum, coeff_tensorProductAlgHom_tmul]
    exact b.sum_repr (z.coeff g)

variable (Γ K D) in
/-- **Canonical base-change isomorphism `K⟦Γ⟧ ⊗[K] D ≃ₐ[K⟦Γ⟧] D⟦Γ⟧`** for finite-dimensional
`D / K`. -/
noncomputable def tensorProductAlgEquiv :
    letI := coefficientAlgebra Γ K D
    K⟦Γ⟧ ⊗[K] D ≃ₐ[K⟦Γ⟧] D⟦Γ⟧ :=
  letI := coefficientAlgebra Γ K D
  AlgEquiv.ofBijective (tensorProductAlgHom Γ K D) (tensorProductAlgHom_bijective (Γ := Γ))

/-- Evaluation of `tensorProductAlgEquiv Γ K D` on pure tensors. -/
@[simp, grind =]
theorem tensorProductAlgEquiv_tmul (f : K⟦Γ⟧) (d : D) :
    tensorProductAlgEquiv Γ K D (f ⊗ₜ[K] d) = mapRingHom (algebraMap K D) f * C d := rfl

/-- Coefficientwise formula for `tensorProductAlgEquiv Γ K D` on pure tensors. -/
theorem coeff_tensorProductAlgEquiv_tmul (f : K⟦Γ⟧) (d : D) (g : Γ) :
    (tensorProductAlgEquiv Γ K D (f ⊗ₜ[K] d)).coeff g = f.coeff g • d :=
  coeff_tensorProductAlgHom_tmul f d g

/-- `tensorProductAlgEquiv Γ K D` intertwines tensor-product `star` with coefficientwise `star`. -/
theorem tensorProductAlgEquiv_star [StarRing K] [StarRing D] [StarModule K D] (z : K⟦Γ⟧ ⊗[K] D) :
    tensorProductAlgEquiv Γ K D (star z) = star (tensorProductAlgEquiv Γ K D z) := by
  induction z using TensorProduct.inductionOn with
  | tmul f d =>
    ext g; rw [TensorProduct.star_tmul, coeff_tensorProductAlgEquiv_tmul, coeff_star, coeff_star,
      coeff_tensorProductAlgEquiv_tmul, star_smul]
  | add x y ihx ihy => simp [map_add, star_add, ihx, ihy]

/-- For a `K`-linear involution on `D`, `tensorProductAlgEquiv Γ K D` intertwines
`LinearMap.lTensor K⟦Γ⟧` with coefficientwise `star` on `D⟦Γ⟧`, without requiring `StarRing K`. -/
theorem tensorProductAlgEquiv_lTensor_star [StarRing D]
    (hσ : ∀ (k : K) (d : D), star (k • d) = k • star d) (z : K⟦Γ⟧ ⊗[K] D) :
    tensorProductAlgEquiv Γ K D
      (LinearMap.lTensor K⟦Γ⟧
        ({ toFun := star, map_add' := star_add, map_smul' := hσ } : D →ₗ[K] D) z) =
      star (tensorProductAlgEquiv Γ K D z) := by
  induction z using TensorProduct.inductionOn with
  | tmul f d =>
    ext g; simp only [LinearMap.lTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk,
      coeff_tensorProductAlgEquiv_tmul, coeff_star, hσ]
  | add x y ihx ihy => simp [map_add, star_add, ihx, ihy]

end TensorProductEquiv

section NoZeroDivisorsTensorProduct

variable {Γ K D : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field K] [Ring D] [Algebra K D] [Module.Finite K D]

/-- If `D` is a finite-dimensional `K`-algebra with no zero divisors, then `K⟦Γ⟧ ⊗[K] D` has no
zero divisors. -/
theorem noZeroDivisors_tensorProduct [NoZeroDivisors D] : NoZeroDivisors (K⟦Γ⟧ ⊗[K] D) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    let := coefficientAlgebra Γ K D
    let f := tensorProductAlgHom Γ K D
    have hf_mul : ∀ a b, f (a * b) = f a * f b := f.map_mul'
    have hf_zero : f 0 = 0 := f.map_zero'
    have hmul : f x * f y = 0 := by rw [← hf_mul, hxy, hf_zero]
    rcases mul_eq_zero.mp hmul with hx | hy
    · exact Or.inl ((tensorProductAlgHom_bijective (Γ := Γ)).injective (hx.trans hf_zero.symm))
    · exact Or.inr ((tensorProductAlgHom_bijective (Γ := Γ)).injective (hy.trans hf_zero.symm))

end NoZeroDivisorsTensorProduct

section DivisionRingFromFinite

variable (Γ K D : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field K] [DivisionRing D] [Algebra K D] [Module.Finite K D]

/-- If `D` is a finite-dimensional division algebra over `K`, then `K⟦Γ⟧ ⊗[K] D` is a division
ring. -/
@[instance_reducible]
noncomputable def divisionRingTensorProduct : DivisionRing (K⟦Γ⟧ ⊗[K] D) := by
  have : NoZeroDivisors (K⟦Γ⟧ ⊗[K] D) := noZeroDivisors_tensorProduct (Γ := Γ) (K := K) (D := D)
  have : Nontrivial (K⟦Γ⟧ ⊗[K] D) := by
    let := coefficientAlgebra Γ K D
    exact (tensorProductAlgEquiv Γ K D).toEquiv.nontrivial
  have : IsDomain (K⟦Γ⟧ ⊗[K] D) := NoZeroDivisors.to_isDomain _
  exact divisionRingOfFiniteDimensional K⟦Γ⟧ (K⟦Γ⟧ ⊗[K] D)

/-- If `D` is a finite-dimensional division algebra over `K`, then `D⟦Γ⟧` is a division ring. -/
@[instance_reducible]
noncomputable def divisionRingOfFinite : DivisionRing D⟦Γ⟧ := by
  letI := coefficientAlgebra Γ K D
  have : Module.Finite K⟦Γ⟧ D⟦Γ⟧ := Module.Finite.equiv (tensorProductAlgEquiv Γ K D).toLinearEquiv
  exact divisionRingOfFiniteDimensional K⟦Γ⟧ D⟦Γ⟧

end DivisionRingFromFinite

end BaseChange

section TignolAnisotropy

variable {Γ D ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Ring D] [NoZeroDivisors D] [StarRing D] [Fintype ι]

/-- **Tignol's exact order formula for diagonal Hermitian forms on `D⟦Γ⟧`.** If `ε : ι → Γ` takes
values in pairwise distinct cosets modulo `2 • Γ`, then for every `a : ι → D⟦Γ⟧`, the order of
`∑ i, star (a i) * single (ε i) 1 * a i` equals
`Finset.univ.inf fun i ↦ (ε i : WithTop Γ) + (a i).orderTop + (a i).orderTop`. -/
theorem orderTop_tignolHermitian {ε : ι → Γ}
    (hε : ∀ i j, i ≠ j → ¬ ∃ g : Γ, ε i - ε j = 2 • g) (a : ι → D⟦Γ⟧) :
    (∑ i, star (a i) * single (ε i) (1 : D) * a i).orderTop =
      Finset.univ.inf fun i ↦ (ε i : WithTop Γ) + (a i).orderTop + (a i).orderTop := by
  rcases subsingleton_or_nontrivial D with _ | _
  · have h0 : ∀ x : D⟦Γ⟧, x = 0 := fun x ↦ by ext g; exact Subsingleton.elim _ _
    rw [h0 (∑ i, star (a i) * single (ε i) (1 : D) * a i), orderTop_zero]
    exact (top_le_iff.mp (Finset.le_inf fun i _ ↦ by rw [h0 (a i), orderTop_zero]; simp)).symm
  · have : IsDomain D := NoZeroDivisors.to_isDomain D
    have hterm : ∀ i : ι, (star (a i) * single (ε i) (1 : D) * a i).orderTop =
        (ε i : WithTop Γ) + (a i).orderTop + (a i).orderTop := fun i ↦ by
      rw [orderTop_mul, orderTop_mul, orderTop_star, orderTop_single one_ne_zero,
        add_comm (a i).orderTop]
    have hne : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι), i ≠ j →
        addVal Γ D (star (a i) * single (ε i) (1 : D) * a i) ≠ ⊤ →
        addVal Γ D (star (a j) * single (ε j) (1 : D) * a j) ≠ ⊤ →
        addVal Γ D (star (a i) * single (ε i) (1 : D) * a i) ≠
          addVal Γ D (star (a j) * single (ε j) (1 : D) * a j) := by
      intro i _ j _ hij hi hj heq
      simp only [addVal_apply, hterm] at hi hj heq
      have hai : a i ≠ 0 := fun h0 ↦ hi (by simp [h0])
      have haj : a j ≠ 0 := fun h0 ↦ hj (by simp [h0])
      rw [← order_eq_orderTop_of_ne_zero hai, ← order_eq_orderTop_of_ne_zero haj,
        ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_eq_coe] at heq
      refine hε i j hij ⟨(a j).order - (a i).order, ?_⟩
      rw [two_nsmul]
      have hsub := congrArg (· - (a i).order - (a i).order - ε j) heq
      abel_nf at hsub ⊢; exact hsub
    simpa only [addVal_apply, hterm] using
      (addVal Γ D).map_sum_eq_inf_of_ne Finset.univ
        (fun i ↦ star (a i) * single (ε i) (1 : D) * a i) hne

/-- **Tignol's anisotropy theorem for diagonal Hermitian forms on `D⟦Γ⟧`.** If `ε : ι → Γ` takes
values in pairwise distinct cosets modulo `2 • Γ`, then the diagonal Hermitian form
`a ↦ ∑ i, star (a i) * single (ε i) 1 * a i` is anisotropic over `D⟦Γ⟧`. -/
theorem tignolHermitian_anisotropic {ε : ι → Γ}
    (hε : ∀ i j, i ≠ j → ¬ ∃ g : Γ, ε i - ε j = 2 • g) {a : ι → D⟦Γ⟧}
    (hsum : ∑ i, star (a i) * single (ε i) (1 : D) * a i = 0) (i : ι) :
    a i = 0 := by
  have hord := orderTop_tignolHermitian hε a
  rw [hsum, orderTop_zero] at hord
  have htop : (ε i : WithTop Γ) + (a i).orderTop + (a i).orderTop = ⊤ :=
    top_le_iff.mp (hord ▸ Finset.inf_le (Finset.mem_univ i))
  by_contra hai
  rw [← order_eq_orderTop_of_ne_zero hai, ← WithTop.coe_add, ← WithTop.coe_add] at htop
  exact WithTop.coe_ne_top htop

/-- **Specialization of Tignol's anisotropy theorem to `Γ_{2, n} = LexLocalizedGroup 2 n` and
rank `k ≤ n`.** -/
theorem tignolHermitian_anisotropic_lexLocalizedGroup {n k : ℕ} (hk : k ≤ n)
    {a : Fin k → D⟦LexLocalizedGroup 2 n⟧}
    (hsum : ∑ i : Fin k, star (a i) * single (lexLocalizedBasis 2 n (Fin.castLE hk i)) (1 : D) *
      a i = 0) (i : Fin k) :
    a i = 0 :=
  tignolHermitian_anisotropic
    (fun _ _ hij ↦ not_exists_sub_eq_nsmul_lexLocalizedBasis (p := 2) fun heq ↦
      hij (Fin.castLE_injective hk heq))
    hsum i

/-- **Tignol's anisotropy theorem on `K⟦Γ⟧ ⊗[K] D`.** Transfer of `tignolHermitian_anisotropic`
across `tensorProductAlgEquiv Γ K D`. -/
theorem tignolHermitian_anisotropic_tensorProduct {K : Type*} [Field K] [StarRing K]
    [Algebra K D] [Module.Finite K D] [StarModule K D] {ε : ι → Γ}
    (hε : ∀ i j, i ≠ j → ¬ ∃ g : Γ, ε i - ε j = 2 • g) {a : ι → K⟦Γ⟧ ⊗[K] D}
    (hsum : ∑ i, star (a i) * (single (ε i) (1 : K) ⊗ₜ[K] (1 : D)) * a i = 0) (i : ι) :
    a i = 0 := by
  let := coefficientAlgebra Γ K D
  let f := tensorProductAlgHom Γ K D
  have hf_mul : ∀ x y, f (x * y) = f x * f y := f.map_mul'
  have hf_zero : f 0 = 0 := f.map_zero'
  let fAdd : (K⟦Γ⟧ ⊗[K] D) →+ D⟦Γ⟧ := ⟨⟨f, hf_zero⟩, f.map_add'⟩
  have he_single : ∀ j : ι, f (single (ε j) (1 : K) ⊗ₜ[K] (1 : D)) = single (ε j) (1 : D) := by
    intro j; ext g; rw [coeff_tensorProductAlgHom_tmul]; by_cases hg : g = ε j <;> simp [hg]
  have hsum' : ∑ j, star (f (a j)) * single (ε j) (1 : D) * f (a j) = 0 := by
    have hmap : fAdd (∑ j, star (a j) * (single (ε j) (1 : K) ⊗ₜ[K] (1 : D)) * a j) = 0 :=
      (congrArg fAdd hsum).trans hf_zero
    rw [map_sum] at hmap
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmap
    change star (f (a j)) * single (ε j) (1 : D) * f (a j) =
      f (star (a j) * (single (ε j) (1 : K) ⊗ₜ[K] (1 : D)) * a j)
    rw [hf_mul, hf_mul, show f (star (a j)) = star (f (a j)) from
      tensorProductAlgEquiv_star (a j), he_single]
  exact (tensorProductAlgHom_bijective (Γ := Γ)).injective
    ((tignolHermitian_anisotropic hε hsum' i).trans hf_zero.symm)

end TignolAnisotropy

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `ℝ⟦LexLocalizedGroup 2 n⟧` is $2$-closed for every `n : ℕ`. -/
theorem isPClosed_two_real_lexLocalizedGroup (n : ℕ) :
    Field.IsPClosed 2 ℝ⟦LexLocalizedGroup 2 n⟧ :=
  isPClosed_hahnSeries_lexLocalizedGroup Real.isPClosed_two

/-- Negative witness: `ℝ⟦ℤ⟧` is not $2$-closed (its value group `ℤ` is not $3$-divisible). -/
theorem not_isPClosed_two_real_int : ¬ Field.IsPClosed 2 ℝ⟦ℤ⟧ := by
  intro h2
  let P : ℝ⟦ℤ⟧[X] := X ^ 3 - Polynomial.C (single (1 : ℤ) (1 : ℝ))
  have hndvd : ¬ 2 ∣ P.natDegree := by rw [show P.natDegree = 3 by simp [P]]; decide
  obtain ⟨y, hy⟩ := h2.exists_isRoot_of_not_dvd_natDegree hndvd
  have hord := congrArg HahnSeries.order (show y ^ 3 = single (1 : ℤ) (1 : ℝ) by
    simpa [P, Polynomial.IsRoot, sub_eq_zero] using hy)
  rw [order_pow, order_single one_ne_zero, nsmul_eq_mul] at hord
  omega

/-- Positive witness for Tignol's anisotropy theorem on `Fin 2` over `ℝ⟦LexLocalizedGroup 2 2⟧`. -/
theorem tignolHermitian_anisotropic_real_fin2 :
    let _ : StarRing ℝ := starRingOfComm
    ∀ (a : Fin 2 → ℝ⟦LexLocalizedGroup 2 2⟧),
      (∑ i : Fin 2, star (a i) * single (lexLocalizedBasis 2 2 i) (1 : ℝ) * a i = 0) →
      ∀ i : Fin 2, a i = 0 := by
  intro _ a hsum i
  exact tignolHermitian_anisotropic_lexLocalizedGroup (n := 2) (k := 2) le_rfl hsum i

/-- Negative witness: when `ε 0 = ε 1 = 0`, the diagonal form over `(ZMod 5)⟦LexLocalizedGroup 2 2⟧`
is isotropic. -/
theorem exists_isotropic_tignolHermitian_zmod5_fin2 :
    let _ : StarRing (ZMod 5) := starRingOfComm
    ∃ a : Fin 2 → (ZMod 5)⟦LexLocalizedGroup 2 2⟧,
      (∑ i : Fin 2, star (a i) * single (0 : LexLocalizedGroup 2 2) (1 : ZMod 5) * a i = 0) ∧
      a 0 ≠ 0 := by
  intro _
  refine ⟨![(1 : (ZMod 5)⟦LexLocalizedGroup 2 2⟧), C (2 : ZMod 5)], ?_, fun h ↦
    (by decide : (1 : ZMod 5) ≠ 0) (by simpa using congrArg (fun x ↦ x.coeff 0) h)⟩
  rw [Fin.sum_univ_two]; ext g
  by_cases hg : g = 0
  · subst hg
    simp only [C_apply, Fin.isValue, Matrix.cons_val_zero, star_one, single_zero_one, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_single, star_ofNat, single_mul_single,
      add_zero, coeff_add', Pi.add_apply, coeff_one, ↓reduceIte, coeff_single_same, coeff_zero]
    decide
  · simp [hg]

/-- Positive `[Nontrivial]` witness for `IsValuationOrthogonal`: `{1}` in `ℚ⟦ℤ⟧`. -/
theorem isValuationOrthogonal_single_witness :
    IsValuationOrthogonal (F := ℚ⟦ℤ⟧) (HahnSeries.valuation ℤ ℚ)
      (fun _ : Fin 1 ↦ (1 : ℚ⟦ℤ⟧)) := fun c i ↦ by fin_cases i; simp

/-- Negative `[Nontrivial]` witness for `IsValuationOrthogonal`: `(1, 1)` in `ℚ⟦ℤ⟧`. -/
theorem not_isValuationOrthogonal_witness :
    ¬ IsValuationOrthogonal (F := ℚ⟦ℤ⟧) (HahnSeries.valuation ℤ ℚ)
      (fun _ : Fin 2 ↦ (1 : ℚ⟦ℤ⟧)) := fun horth ↦ by
  have h := horth ![1, -1] 0; simp [Fin.sum_univ_two] at h

end Witnesses

end HahnSeries
