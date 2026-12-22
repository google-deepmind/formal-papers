module

public import PaperLib.Topology.Coarse.BorstOrdinal
public import PaperLib.Topology.Coarse.MetricCover
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.Coarse.EuclideanDimension

/-!
# Transfinite Asymptotic Dimension and Complementary-Finite Asymptotic Dimension

This module develops transfinite extensions of Gromov's asymptotic dimension on pseudometric spaces:
Radul's Borst-rank transfinite asymptotic dimension `Metric.trasdim` (together with subset and
dyadic-scale variants `Metric.trasdimSet`, `Metric.trasdimFamilySet`, `Metric.trasdimTwoFamilySet`),
Wu--Zhu's complementary-finite asymptotic dimension `Metric.coasdim` (`Metric.HasCoasdimLESet`,
`Metric.HasCoasdimLE`, `Metric.coasdimSet`), the comparison `Metric.trasdim_le_coasdim`, the
Bell--Dranishnikov separated-union criterion `CoarseSpace.hasAsymptoticDimLE_of_separated_union`,
the Zhu--Wu bounded-defect integer-lattice coloring lemma
`Metric.exists_bounded_defect_int_coloring`, and concrete dimension evaluations on `ℝ`, `ℤ`,
`Fin d → ℤ`, `Fin d → ℝ`, `EuclideanSpace ℝ (Fin d)`, and bounded spaces.

## Main declarations

- `Ordinal.limitPart`, `Ordinal.natPart`, `Ordinal.limitPart_add_natPart`,
  `Ordinal.isSuccPrelimit_limitPart`, `Ordinal.limitPart_eq_zero_or_isSuccLimit`,
  `Ordinal.natPart_eq_zero_iff`, `Ordinal.lt_omega0_iff_limitPart_eq_zero`,
  `Ordinal.omega0_le_iff_isSuccLimit_limitPart`: canonical decomposition $\xi = \lambda(\xi) +
  n(\xi)$ in `Ordinal.{0}`.
- `Metric.trasdimFamilySet`, `Metric.trasdimTwoFamilySet`, `Metric.trasdimFamily`,
  `Metric.trasdimTwoFamily`, `Metric.trasdimSet`, `Metric.trasdim`: Radul's transfinite asymptotic
  dimension via `Borst.ord`, including inclusiveness, dyadic-scale equivalence
  (`Metric.ord_trasdimFamilySet_eq_trasdimTwoFamilySet`), subspace coincidence, and isometric
  monotonicity.
- `Metric.HasCoasdimLESet`, `Metric.HasCoasdimLE`, `Metric.coasdimSet`, `Metric.coasdim`:
  Wu--Zhu's complementary-finite asymptotic dimension in `WithBot (WithTop Ordinal.{0})`,
  Galois characterizations, agreement with `CoarseSpace.asymptoticDim` on finite ordinals,
  isometric and subspace permanence, and the finite union formula `Metric.coasdimSet_union`.
- `Borst.ord_le_add_nat_of_forall_deriv_lt`, `Metric.HasCoasdimLESet.trasdimSet_le`,
  `Metric.HasCoasdimLE.trasdim_le`, `Metric.trasdimSet_le_coasdimSet`,
  `Metric.trasdim_le_coasdim`: the fundamental comparison $\mathrm{trasdim}(X) \le
  \mathrm{coasdim}(X)$.
- `CoarseSpace.hasAsymptoticDimLE_of_separated_union`, `Metric.hasCoasdimLE_of_separated_union`,
  `Metric.exists_bounded_defect_int_coloring`, `Metric.exists_pow_bounded_defect_int_coloring`:
  Bell--Dranishnikov's separated-union theorem and Zhu--Wu's bounded-defect coloring lemma.
- Concrete witnesses: `Metric.trasdim_of_isEmpty`, `Metric.coasdim_of_isEmpty`,
  `Metric.trasdim_of_boundedSpace`, `Metric.coasdim_of_boundedSpace`, `Metric.coasdim_real`,
  `Metric.coasdim_int`, `Metric.coasdim_pi_int`, `Metric.coasdim_pi_real`,
  `Metric.coasdim_euclideanSpace`, `Metric.trasdim_real`, `Metric.trasdim_int`,
  `Metric.not_hasCoasdimLE_zero_real`.

## References

* Yan Wu, Jingming Zhu, Taras Radul, *On metric spaces with given transfinite asymptotic
  dimensions*, arXiv:2007.07416 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Ordinal

section Decomposition

/-- The limit part $\lambda(\xi) = \omega \cdot (\xi / \omega)$ of an ordinal `ξ : Ordinal.{0}`,
equal to `0` when `ξ < ω` and a limit ordinal otherwise. -/
noncomputable def limitPart (ξ : Ordinal.{0}) : Ordinal.{0} := ω * (ξ / ω)

/-- Definitional unfolding of `Ordinal.limitPart`. -/
theorem limitPart_def (ξ : Ordinal.{0}) : limitPart ξ = ω * (ξ / ω) := rfl

/-- The finite remainder part $n(\xi) \in \mathbb{N}$ of an ordinal `ξ : Ordinal.{0}`,
corresponding to `ξ % ω`. -/
noncomputable def natPart (ξ : Ordinal.{0}) : ℕ := (ξ % ω).card.toNat

/-- Definitional unfolding of `Ordinal.natPart`. -/
theorem natPart_def (ξ : Ordinal.{0}) : natPart ξ = (ξ % ω).card.toNat := rfl

/-- Casting `Ordinal.natPart ξ` back to `Ordinal.{0}` recovers `ξ % ω`. -/
theorem natCast_natPart_eq_mod (ξ : Ordinal.{0}) : (natPart ξ : Ordinal.{0}) = ξ % ω := by
  have hlt : (ξ % ω).card < Cardinal.aleph0 :=
    Ordinal.card_lt_aleph0.mpr (Ordinal.mod_lt ξ Ordinal.omega0_ne_zero)
  exact (Ordinal.card_eq_nat.mp (Cardinal.cast_toNat_of_lt_aleph0 hlt).symm).symm

/-- Canonical decomposition $\lambda(\xi) + n(\xi) = \xi$. -/
@[simp]
theorem limitPart_add_natPart (ξ : Ordinal.{0}) : limitPart ξ + natPart ξ = ξ := by
  rw [limitPart_def, natCast_natPart_eq_mod, Ordinal.div_add_mod]

/-- The limit part `Ordinal.limitPart ξ` is bounded above by `ξ`. -/
theorem limitPart_le (ξ : Ordinal.{0}) : limitPart ξ ≤ ξ := Ordinal.mul_div_le ξ ω

/-- Monotonicity of `Ordinal.limitPart`. -/
theorem limitPart_mono : Monotone limitPart :=
  fun _ _ h ↦ mul_le_mul_right (Ordinal.div_le_left h ω) ω

/-- `Ordinal.limitPart ξ` is always an `Order.IsSuccPrelimit` ordinal (`0` or a limit ordinal). -/
theorem isSuccPrelimit_limitPart (ξ : Ordinal.{0}) : Order.IsSuccPrelimit (limitPart ξ) :=
  Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr ⟨ξ / ω, rfl⟩

/-- `Ordinal.limitPart ξ` is either `0` or a limit ordinal `Order.IsSuccLimit`. -/
theorem limitPart_eq_zero_or_isSuccLimit (ξ : Ordinal.{0}) :
    limitPart ξ = 0 ∨ Order.IsSuccLimit (limitPart ξ) := by
  rcases eq_or_ne (limitPart ξ) 0 with h0 | hne
  · exact Or.inl h0
  · exact Or.inr (Ordinal.isSuccLimit_iff.mpr ⟨hne, isSuccPrelimit_limitPart ξ⟩)

@[simp] theorem limitPart_natCast (n : ℕ) : limitPart n = 0 := by
  rw [limitPart_def, Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), mul_zero]

@[simp] theorem natPart_natCast (n : ℕ) : natPart n = n := by
  rw [natPart_def, Ordinal.natCast_mod_omega0, Ordinal.card_eq_nat.mpr rfl, Cardinal.toNat_natCast]

@[simp] theorem limitPart_zero : limitPart 0 = 0 := by simpa using limitPart_natCast 0

@[simp] theorem natPart_zero : natPart 0 = 0 := by simpa using natPart_natCast 0

@[simp] theorem limitPart_omega0 : limitPart ω = ω := by simp [limitPart_def]

@[simp] theorem natPart_omega0 : natPart ω = 0 := by simp [natPart_def]

@[simp] theorem limitPart_add_natCast (ξ : Ordinal.{0}) (n : ℕ) :
    limitPart (ξ + n) = limitPart ξ := by
  conv_lhs => rw [← limitPart_add_natPart ξ, add_assoc, ← Nat.cast_add]
  rw [limitPart_def, limitPart_def, Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 _), add_zero]

@[simp] theorem natPart_add_natCast (ξ : Ordinal.{0}) (n : ℕ) :
    natPart (ξ + n) = natPart ξ + n := by
  conv_lhs => rw [← limitPart_add_natPart ξ, add_assoc, ← Nat.cast_add]
  rw [natPart_def, limitPart_def, Ordinal.mul_add_mod_self, Ordinal.natCast_mod_omega0,
    Ordinal.card_eq_nat.mpr rfl, Cardinal.toNat_natCast]

@[simp] theorem limitPart_add_one (ξ : Ordinal.{0}) : limitPart (ξ + 1) = limitPart ξ := by
  simpa using limitPart_add_natCast ξ 1

@[simp] theorem natPart_add_one (ξ : Ordinal.{0}) : natPart (ξ + 1) = natPart ξ + 1 := by
  simpa using natPart_add_natCast ξ 1

@[simp] theorem limitPart_limitPart (ξ : Ordinal.{0}) : limitPart (limitPart ξ) = limitPart ξ := by
  simp [limitPart_def]

@[simp] theorem natPart_limitPart (ξ : Ordinal.{0}) : natPart (limitPart ξ) = 0 := by
  simp [natPart_def, limitPart_def]

/-- `Ordinal.natPart ξ = 0` iff `ξ = 0` or `Order.IsSuccLimit ξ`. -/
theorem natPart_eq_zero_iff (ξ : Ordinal.{0}) :
    natPart ξ = 0 ↔ ξ = 0 ∨ Order.IsSuccLimit ξ := by
  rw [← Nat.cast_inj (R := Ordinal.{0}), Nat.cast_zero, natCast_natPart_eq_mod,
    ← Ordinal.dvd_iff_mod_eq_zero, ← Ordinal.isSuccPrelimit_iff_omega0_dvd]
  rcases eq_or_ne ξ 0 with rfl | hne <;> simp [Ordinal.isSuccLimit_iff, *]

/-- An ordinal `ξ : Ordinal.{0}` is finite (`ξ < ω`) iff `Ordinal.limitPart ξ = 0`. -/
theorem lt_omega0_iff_limitPart_eq_zero (ξ : Ordinal.{0}) : ξ < ω ↔ limitPart ξ = 0 :=
  ⟨fun h ↦ let ⟨n, hn⟩ := Ordinal.lt_omega0.mp h; hn ▸ limitPart_natCast n,
   fun h ↦ by rw [← limitPart_add_natPart ξ, h, zero_add]; exact Ordinal.natCast_lt_omega0 _⟩

/-- An ordinal `ξ : Ordinal.{0}` is infinite (`ω ≤ ξ`) iff
`Order.IsSuccLimit (Ordinal.limitPart ξ)`. -/
theorem omega0_le_iff_isSuccLimit_limitPart (ξ : Ordinal.{0}) :
    ω ≤ ξ ↔ Order.IsSuccLimit (limitPart ξ) := by
  rw [← not_lt, lt_omega0_iff_limitPart_eq_zero]
  rcases limitPart_eq_zero_or_isSuccLimit ξ with h0 | hlim
  · exact iff_of_false (not_not.mpr h0) (fun h ↦ h.ne_bot h0)
  · exact iff_of_true hlim.ne_bot hlim

end Decomposition

end Ordinal

namespace Metric

section TransfiniteAsymptoticDimension

private def scaleFamilySet (scale : ℕ → ℝ) {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    Set (Finset ℕ) :=
  {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
    (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, IsBoundedCover D (𝒰 i)) ∧
    (∀ i, IsScaleDisjointFamily (scale i.val) (𝒰 i)) ∧ S ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)}

private lemma mem_scaleFamilySet_iff_no_ambient {scale : ℕ → ℝ} {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {σ : Finset ℕ} :
    σ ∈ scaleFamilySet scale S ↔
      σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
        (∀ i, IsBoundedCover D (𝒰 i)) ∧ (∀ i, IsScaleDisjointFamily (scale i.val) (𝒰 i)) ∧
        S ⊆ ⋃ i : σ, ⋃₀ (𝒰 i) := by
  refine and_congr_right fun _ ↦ not_congr ⟨fun ⟨D, hD, 𝒰, _, hB, hDis, hCov⟩ ↦
    ⟨D, hD, 𝒰, hB, hDis, hCov⟩, fun ⟨D, hD, 𝒰, hB, hDis, hCov⟩ ↦
    ⟨D, hD, fun i ↦ (· ∩ S) '' 𝒰 i, by rintro _ _ ⟨_, _, rfl⟩; exact inter_subset_right,
      by rintro i _ ⟨U, hU, rfl⟩ x hx y hy; exact hB i U hU x hx.1 y hy.1,
      by rintro i _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne x hx y hy
         exact hDis i hU₁ hU₂ (fun h ↦ hne (congrArg (· ∩ S) h)) x hx.1 y hy.1,
      fun x hx ↦ let ⟨i, U, hU, hxU⟩ := mem_iUnion.mp (hCov hx)
        mem_iUnion.mpr ⟨i, U ∩ S, ⟨U, hU, rfl⟩, hxU, hx⟩⟩⟩

private lemma isInclusive_scaleFamilySet (scale : ℕ → ℝ) {X : Type*} [PseudoMetricSpace X]
    (S : Set X) : Borst.IsInclusive (scaleFamilySet scale S) := by
  classical
  rintro σ τ ⟨_, hσ⟩ hτ hτσ
  refine ⟨hτ, fun ⟨D, hD, 𝒰, hsub, hBdd, hDisj, hCov⟩ ↦ hσ
    ⟨D, hD, fun i ↦ if hi : i.val ∈ τ then 𝒰 ⟨i.val, hi⟩ else ∅, ?_, ?_, ?_, ?_⟩⟩
  · intro i U hU; by_cases hi : i.val ∈ τ <;> simp only [hi, ↓reduceDIte] at hU
    exacts [hsub ⟨i.val, hi⟩ U hU, hU.elim]
  · intro i; by_cases hi : i.val ∈ τ <;> simp only [hi, ↓reduceDIte]
    exacts [hBdd ⟨i.val, hi⟩, fun _ h ↦ h.elim]
  · intro i; by_cases hi : i.val ∈ τ <;> simp only [hi, ↓reduceDIte]
    exacts [hDisj ⟨i.val, hi⟩, Set.pairwise_empty _]
  · intro x hx; obtain ⟨j, hj⟩ := mem_iUnion.mp (hCov hx)
    exact mem_iUnion.mpr ⟨⟨j.val, hτσ j.property⟩, by simpa [j.property] using hj⟩

private lemma scaleFamilySet_mono_set (scale : ℕ → ℝ) {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hAB : A ⊆ B) : scaleFamilySet scale A ⊆ scaleFamilySet scale B := by
  intro σ hσ; rw [mem_scaleFamilySet_iff_no_ambient] at hσ ⊢
  exact ⟨hσ.1, fun ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ ↦ hσ.2 ⟨D, hD, 𝒰, hBdd, hDisj, hAB.trans hCov⟩⟩

private lemma scaleFamilySet_empty (scale : ℕ → ℝ) {X : Type*} [PseudoMetricSpace X] :
    scaleFamilySet scale (∅ : Set X) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hσ ↦ hσ.2 ⟨0, le_rfl, fun _ ↦ ∅,
    fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ ↦ Set.pairwise_empty _, empty_subset _⟩

private lemma isometry_scaleFamilySet_subset (scale : ℕ → ℝ) {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (S : Set X) :
    scaleFamilySet scale S ⊆ scaleFamilySet scale (f '' S) := by
  intro σ hσ; rw [mem_scaleFamilySet_iff_no_ambient] at hσ ⊢
  refine ⟨hσ.1, fun ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ ↦ hσ.2 ⟨D, hD, fun i ↦ (f ⁻¹' ·) '' 𝒰 i,
    by rintro i _ ⟨U, hU, rfl⟩ x hx y hy
       simpa only [hf.dist_eq] using hBdd i U hU (f x) hx (f y) hy,
    by rintro i _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne x hx y hy
       simpa only [hf.dist_eq] using
         hDisj i hU₁ hU₂ (fun h ↦ hne (congrArg (f ⁻¹' ·) h)) (f x) hx (f y) hy,
    fun x hx ↦ let ⟨i, U, hU, hfxU⟩ := mem_iUnion.mp (hCov (mem_image_of_mem f hx))
      mem_iUnion.mpr ⟨i, f ⁻¹' U, ⟨U, hU, rfl⟩, hfxU⟩⟩⟩

private lemma scaleFamilySet_univ_subtype (scale : ℕ → ℝ) {X : Type*} [PseudoMetricSpace X]
    (S : Set X) : scaleFamilySet scale (Set.univ : Set ↥S) = scaleFamilySet scale S := by
  refine subset_antisymm ?_ fun σ hσ ↦ ⟨hσ.1, fun ⟨D, hD, 𝒰, _, hBdd, hDisj, hCov⟩ ↦ hσ.2 ?_⟩
  · have hsub := isometry_scaleFamilySet_subset scale (isometry_subtypeVal (s := S)) Set.univ
    rwa [Subtype.coe_image_univ] at hsub
  · refine ⟨D, hD, fun i ↦ ((Subtype.val : S → X) '' ·) '' 𝒰 i,
      by rintro _ _ ⟨_, _, rfl⟩; exact Subtype.coe_image_subset S _,
      by rintro i _ ⟨U, hU, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hBdd i U hU a ha b hb,
      by rintro i _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
         exact hDisj i hU₁ hU₂ (fun h ↦ hne (congrArg ((Subtype.val : S → X) '' ·) h)) a ha b hb,
      fun x hx ↦ let ⟨i, U, hU, hxU⟩ := mem_iUnion.mp (hCov (mem_univ (⟨x, hx⟩ : ↥S)))
        mem_iUnion.mpr ⟨i, Subtype.val '' U, ⟨U, hU, rfl⟩, ⟨⟨x, hx⟩, hxU, rfl⟩⟩⟩

/-- Radul's finset family `A(S, d)` for transfinite asymptotic dimension of a subset `S ⊆ X`:
nonempty finite sets `σ : Finset ℕ` for which `S` admits no uniformly bounded cover partitioned
into `i`-disjoint families for `i ∈ σ`. -/
def trasdimFamilySet {X : Type*} [PseudoMetricSpace X] (S : Set X) : Set (Finset ℕ) :=
  {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
    (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, IsBoundedCover D (𝒰 i)) ∧
    (∀ i, IsScaleDisjointFamily (i.val : ℝ) (𝒰 i)) ∧ S ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)}

/-- Definitional unfolding of `Metric.trasdimFamilySet`. -/
theorem trasdimFamilySet_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    trasdimFamilySet S = {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D)
      (𝒰 : σ → Set (Set X)), (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, IsBoundedCover D (𝒰 i)) ∧
      (∀ i, IsScaleDisjointFamily (i.val : ℝ) (𝒰 i)) ∧ S ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)} := rfl

/-- Radul's dyadic-scale finset family `A₂(S, d)`, replacing `i` by `2 ^ i`. -/
def trasdimTwoFamilySet {X : Type*} [PseudoMetricSpace X] (S : Set X) : Set (Finset ℕ) :=
  {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
    (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, IsBoundedCover D (𝒰 i)) ∧
    (∀ i, IsScaleDisjointFamily ((2 : ℝ) ^ i.val) (𝒰 i)) ∧ S ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)}

/-- Definitional unfolding of `Metric.trasdimTwoFamilySet`. -/
theorem trasdimTwoFamilySet_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    trasdimTwoFamilySet S = {σ : Finset ℕ | σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D)
      (𝒰 : σ → Set (Set X)), (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, IsBoundedCover D (𝒰 i)) ∧
      (∀ i, IsScaleDisjointFamily ((2 : ℝ) ^ i.val) (𝒰 i)) ∧ S ⊆ ⋃ i : σ, ⋃₀ (𝒰 i)} := rfl

/-- Global Radul finset family `A(X, d) = trasdimFamilySet Set.univ`. -/
def trasdimFamily (X : Type*) [PseudoMetricSpace X] : Set (Finset ℕ) :=
  trasdimFamilySet (Set.univ : Set X)

theorem trasdimFamily_def (X : Type*) [PseudoMetricSpace X] :
    trasdimFamily X = trasdimFamilySet (Set.univ : Set X) := rfl

/-- Global dyadic-scale Radul finset family `A₂(X, d) = trasdimTwoFamilySet Set.univ`. -/
def trasdimTwoFamily (X : Type*) [PseudoMetricSpace X] : Set (Finset ℕ) :=
  trasdimTwoFamilySet (Set.univ : Set X)

theorem trasdimTwoFamily_def (X : Type*) [PseudoMetricSpace X] :
    trasdimTwoFamily X = trasdimTwoFamilySet (Set.univ : Set X) := rfl

/-- Radul's **transfinite asymptotic dimension** `trasdimSet S := Borst.ord (trasdimFamilySet S)`
of a subset `S ⊆ X`, valued in `WithTop Ordinal.{0}`. -/
noncomputable def trasdimSet {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    WithTop Ordinal.{0} := Borst.ord (trasdimFamilySet S)

theorem trasdimSet_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    trasdimSet S = Borst.ord (trasdimFamilySet S) := rfl

/-- Radul's **transfinite asymptotic dimension** `trasdim X := Borst.ord (trasdimFamily X)` of a
pseudometric space `X`, valued in `WithTop Ordinal.{0}`. -/
noncomputable def trasdim (X : Type*) [PseudoMetricSpace X] : WithTop Ordinal.{0} :=
  trasdimSet (Set.univ : Set X)

theorem trasdim_def (X : Type*) [PseudoMetricSpace X] :
    trasdim X = trasdimSet (Set.univ : Set X) := rfl

@[simp] theorem trasdimSet_univ (X : Type*) [PseudoMetricSpace X] :
    trasdimSet (Set.univ : Set X) = trasdim X := rfl

/-- Characterization of `Metric.trasdimFamilySet` without ambient subset conditions `U ⊆ S`. -/
theorem mem_trasdimFamilySet_iff_no_ambient {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {σ : Finset ℕ} :
    σ ∈ trasdimFamilySet S ↔
      σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
        (∀ i, IsBoundedCover D (𝒰 i)) ∧ (∀ i, IsScaleDisjointFamily (i.val : ℝ) (𝒰 i)) ∧
        S ⊆ ⋃ i : σ, ⋃₀ (𝒰 i) :=
  mem_scaleFamilySet_iff_no_ambient (scale := fun n : ℕ ↦ (n : ℝ))

/-- Characterization of `Metric.trasdimTwoFamilySet` without ambient subset conditions `U ⊆ S`. -/
theorem mem_trasdimTwoFamilySet_iff_no_ambient {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {σ : Finset ℕ} :
    σ ∈ trasdimTwoFamilySet S ↔
      σ.Nonempty ∧ ¬ ∃ (D : ℝ) (_ : 0 ≤ D) (𝒰 : σ → Set (Set X)),
        (∀ i, IsBoundedCover D (𝒰 i)) ∧
        (∀ i, IsScaleDisjointFamily ((2 : ℝ) ^ i.val) (𝒰 i)) ∧ S ⊆ ⋃ i : σ, ⋃₀ (𝒰 i) :=
  mem_scaleFamilySet_iff_no_ambient (scale := fun n : ℕ ↦ (2 : ℝ) ^ n)

@[simp] theorem trasdimFamilySet_empty (X : Type*) [PseudoMetricSpace X] :
    trasdimFamilySet (∅ : Set X) = ∅ := scaleFamilySet_empty (fun n : ℕ ↦ (n : ℝ))

@[simp] theorem trasdimTwoFamilySet_empty (X : Type*) [PseudoMetricSpace X] :
    trasdimTwoFamilySet (∅ : Set X) = ∅ := scaleFamilySet_empty (fun n : ℕ ↦ (2 : ℝ) ^ n)

@[simp] theorem trasdimSet_empty (X : Type*) [PseudoMetricSpace X] :
    trasdimSet (∅ : Set X) = 0 := by rw [trasdimSet_def, trasdimFamilySet_empty, Borst.ord_empty]

theorem isInclusive_trasdimFamilySet {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    Borst.IsInclusive (trasdimFamilySet S) := isInclusive_scaleFamilySet (fun n : ℕ ↦ (n : ℝ)) S

theorem isInclusive_trasdimTwoFamilySet {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    Borst.IsInclusive (trasdimTwoFamilySet S) :=
  isInclusive_scaleFamilySet (fun n : ℕ ↦ (2 : ℝ) ^ n) S

theorem trasdimFamilySet_mono_set {X : Type*} [PseudoMetricSpace X] {A B : Set X} (h : A ⊆ B) :
    trasdimFamilySet A ⊆ trasdimFamilySet B :=
  scaleFamilySet_mono_set (fun n : ℕ ↦ (n : ℝ)) h

theorem trasdimTwoFamilySet_mono_set {X : Type*} [PseudoMetricSpace X] {A B : Set X} (h : A ⊆ B) :
    trasdimTwoFamilySet A ⊆ trasdimTwoFamilySet B :=
  scaleFamilySet_mono_set (fun n : ℕ ↦ (2 : ℝ) ^ n) h

@[gcongr] theorem trasdimSet_mono {X : Type*} [PseudoMetricSpace X] {A B : Set X} (h : A ⊆ B) :
    trasdimSet A ≤ trasdimSet B := Borst.ord_mono (trasdimFamilySet_mono_set h)

/-- Every member of `Metric.trasdimFamilySet S` belongs to `Metric.trasdimTwoFamilySet S`. -/
theorem trasdimFamilySet_subset_trasdimTwoFamilySet {X : Type*} [PseudoMetricSpace X]
    (S : Set X) : trasdimFamilySet S ⊆ trasdimTwoFamilySet S := by
  intro σ hσ
  rw [mem_trasdimFamilySet_iff_no_ambient] at hσ; rw [mem_trasdimTwoFamilySet_iff_no_ambient]
  refine ⟨hσ.1, fun ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ ↦ hσ.2 ⟨D, hD, 𝒰, hBdd, fun i ↦ ?_, hCov⟩⟩
  exact (hDisj i).anti_radius (by exact_mod_cast (Nat.lt_two_pow_self (n := i.val)).le)

/-- Dyadic-scale invariance: `Borst.ord (trasdimFamilySet S) =
Borst.ord (trasdimTwoFamilySet S)`. -/
theorem ord_trasdimFamilySet_eq_trasdimTwoFamilySet {X : Type*} [PseudoMetricSpace X]
    (S : Set X) : Borst.ord (trasdimFamilySet S) = Borst.ord (trasdimTwoFamilySet S) := by
  refine le_antisymm (Borst.ord_mono (trasdimFamilySet_subset_trasdimTwoFamilySet S)) ?_
  refine Borst.ord_le_of_embedding ⟨(2 ^ ·), Nat.pow_right_injective (le_refl 2)⟩ ?_
  intro σ hσ hσne
  rw [mem_trasdimTwoFamilySet_iff_no_ambient] at hσ; rw [mem_trasdimFamilySet_iff_no_ambient]
  refine ⟨hσne.map, fun ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ ↦ hσ.2 ?_⟩
  refine ⟨D, hD, fun i ↦ 𝒰 ⟨2 ^ i.val, Finset.mem_map_of_mem _ i.property⟩,
    fun i ↦ hBdd ⟨2 ^ i.val, Finset.mem_map_of_mem _ i.property⟩,
    fun i ↦ by simpa using hDisj ⟨2 ^ i.val, Finset.mem_map_of_mem _ i.property⟩, fun x hx ↦ ?_⟩
  obtain ⟨j, U, hU, hxU⟩ := mem_iUnion.mp (hCov hx)
  obtain ⟨k, hkσ, hkj⟩ := Finset.mem_map.mp j.property
  refine mem_iUnion.mpr ⟨⟨k, hkσ⟩, U, ?_, hxU⟩
  dsimp only; convert hU using 2; exact Subtype.ext hkj

/-- Global dyadic-scale invariance: `trasdim X = Borst.ord (trasdimTwoFamily X)`. -/
theorem trasdim_eq_ord_trasdimTwoFamily (X : Type*) [PseudoMetricSpace X] :
    trasdim X = Borst.ord (trasdimTwoFamily X) :=
  ord_trasdimFamilySet_eq_trasdimTwoFamilySet (Set.univ : Set X)

theorem trasdimFamily_subtype_eq {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    trasdimFamily ↥S = trasdimFamilySet S := scaleFamilySet_univ_subtype (fun n : ℕ ↦ (n : ℝ)) S

theorem trasdimTwoFamily_subtype_eq {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    trasdimTwoFamily ↥S = trasdimTwoFamilySet S :=
  scaleFamilySet_univ_subtype (fun n : ℕ ↦ (2 : ℝ) ^ n) S

theorem trasdim_subtype_eq_trasdimSet {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    trasdim ↥S = trasdimSet S := by
  rw [trasdim_def, trasdimSet_def, ← trasdimFamily_def, trasdimFamily_subtype_eq, trasdimSet_def]

theorem _root_.Isometry.trasdimFamilySet_subset {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (S : Set X) :
    trasdimFamilySet S ⊆ trasdimFamilySet (f '' S) :=
  isometry_scaleFamilySet_subset (fun n : ℕ ↦ (n : ℝ)) hf S

theorem _root_.Isometry.trasdimTwoFamilySet_subset {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (S : Set X) :
    trasdimTwoFamilySet S ⊆ trasdimTwoFamilySet (f '' S) :=
  isometry_scaleFamilySet_subset (fun n : ℕ ↦ (2 : ℝ) ^ n) hf S

theorem _root_.Isometry.trasdimSet_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (S : Set X) : trasdimSet S ≤ trasdimSet (f '' S) :=
  Borst.ord_mono (hf.trasdimFamilySet_subset S)

theorem _root_.Isometry.trasdim_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) : trasdim X ≤ trasdim Y :=
  (hf.trasdimSet_le Set.univ).trans (trasdimSet_mono (Set.subset_univ _))

end TransfiniteAsymptoticDimension

section ComplementaryFiniteAsymptoticDimension

/-- Wu--Zhu's inductive predicate `HasCoasdimLESet S γ`, expressing that `S ⊆ X` has
complementary-finite asymptotic dimension at most `γ = λ(γ) + n(γ)`. -/
def HasCoasdimLESet {X : Type*} [PseudoMetricSpace X] (S : Set X) (γ : Ordinal.{0}) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Fin (Ordinal.natPart γ + 1) → Set (Set X),
    (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, IsBoundedCover D (𝒰 i)) ∧
    (∀ i, IsScaleDisjointFamily r (𝒰 i)) ∧
    let R := S \ ⋃ i, ⋃₀ (𝒰 i)
    if Ordinal.limitPart γ = 0 then R = ∅
    else ∃ β : Set.Iio (Ordinal.limitPart γ), HasCoasdimLESet R β.val
termination_by γ
decreasing_by exact lt_of_lt_of_le β.property (Ordinal.limitPart_le γ)

/-- Unfolding characterization of `Metric.HasCoasdimLESet`. -/
theorem hasCoasdimLESet_def {X : Type*} [PseudoMetricSpace X] (S : Set X) (γ : Ordinal.{0}) :
    HasCoasdimLESet S γ ↔
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : Fin (Ordinal.natPart γ + 1) → Set (Set X),
        (∀ i, ∀ U ∈ 𝒰 i, U ⊆ S) ∧ (∀ i, IsBoundedCover D (𝒰 i)) ∧
        (∀ i, IsScaleDisjointFamily r (𝒰 i)) ∧
        let R := S \ ⋃ i, ⋃₀ (𝒰 i)
        if Ordinal.limitPart γ = 0 then R = ∅
        else ∃ β < Ordinal.limitPart γ, HasCoasdimLESet R β := by
  conv_lhs => unfold HasCoasdimLESet
  simp [Set.mem_Iio]

/-- Global complementary-finite asymptotic dimension bound `HasCoasdimLE γ X`. -/
def HasCoasdimLE (γ : Ordinal.{0}) (X : Type*) [PseudoMetricSpace X] : Prop :=
  HasCoasdimLESet (Set.univ : Set X) γ

theorem hasCoasdimLE_def (γ : Ordinal.{0}) (X : Type*) [PseudoMetricSpace X] :
    HasCoasdimLE γ X ↔ HasCoasdimLESet (Set.univ : Set X) γ := Iff.rfl

@[simp] theorem hasCoasdimLESet_univ_iff {X : Type*} [PseudoMetricSpace X] {γ : Ordinal.{0}} :
    HasCoasdimLESet (Set.univ : Set X) γ ↔ HasCoasdimLE γ X := Iff.rfl

/-- Wu--Zhu's **complementary-finite asymptotic dimension** `coasdimSet S` of a subset `S ⊆ X`,
valued in `WithBot (WithTop Ordinal.{0})`, taking `⊥` (`-1`) on `∅` and `⊤` (`∞`) when no
ordinal bound exists. -/
noncomputable def coasdimSet {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    WithBot (WithTop Ordinal.{0}) :=
  if S = ∅ then ⊥ else
    ((sInf ((WithTop.some : Ordinal.{0} → WithTop Ordinal.{0}) ''
      {γ : Ordinal.{0} | HasCoasdimLESet S γ}) : WithTop Ordinal.{0}) :
        WithBot (WithTop Ordinal.{0}))

theorem coasdimSet_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    coasdimSet S = if S = ∅ then ⊥ else
      ((sInf ((WithTop.some : Ordinal.{0} → WithTop Ordinal.{0}) ''
        {γ : Ordinal.{0} | HasCoasdimLESet S γ}) : WithTop Ordinal.{0}) :
          WithBot (WithTop Ordinal.{0})) := rfl

/-- Global **complementary-finite asymptotic dimension** `coasdim X := coasdimSet Set.univ`. -/
noncomputable def coasdim (X : Type*) [PseudoMetricSpace X] : WithBot (WithTop Ordinal.{0}) :=
  coasdimSet (Set.univ : Set X)

theorem coasdim_def (X : Type*) [PseudoMetricSpace X] :
    coasdim X = coasdimSet (Set.univ : Set X) := rfl

@[simp] theorem coasdimSet_univ (X : Type*) [PseudoMetricSpace X] :
    coasdimSet (Set.univ : Set X) = coasdim X := rfl

@[simp] theorem hasCoasdimLESet_empty {X : Type*} [PseudoMetricSpace X] (γ : Ordinal.{0}) :
    HasCoasdimLESet (∅ : Set X) γ := by
  have h0 : HasCoasdimLESet (∅ : Set X) 0 := by
    rw [hasCoasdimLESet_def]
    exact fun _ _ ↦ ⟨0, le_rfl, fun _ ↦ ∅, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim,
      fun _ ↦ Set.pairwise_empty _, by simp⟩
  rw [hasCoasdimLESet_def]
  refine fun _ _ ↦ ⟨0, le_rfl, fun _ ↦ ∅, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim,
    fun _ ↦ Set.pairwise_empty _, ?_⟩
  split_ifs with hlim
  · simp
  · exact ⟨0, bot_lt_iff_ne_bot.mpr hlim, by simpa using h0⟩

/-- Monotonicity of `Metric.HasCoasdimLESet` in the ordinal bound `γ`. -/
theorem hasCoasdimLESet_mono_ord {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {γ₁ γ₂ : Ordinal.{0}} (h : HasCoasdimLESet S γ₁) (hγ : γ₁ ≤ γ₂) :
    HasCoasdimLESet S γ₂ := by
  have hlim_le : Ordinal.limitPart γ₁ ≤ Ordinal.limitPart γ₂ := Ordinal.limitPart_mono hγ
  rcases hlim_le.eq_or_lt with hlim_eq | hlim_lt
  · have hnat_le : Ordinal.natPart γ₁ ≤ Ordinal.natPart γ₂ := by
      have h1 := hγ
      rw [← Ordinal.limitPart_add_natPart γ₁, ← Ordinal.limitPart_add_natPart γ₂, hlim_eq] at h1
      exact Nat.cast_le.mp ((add_le_add_iff_left (Ordinal.limitPart γ₂)).mp h1)
    rw [hasCoasdimLESet_def] at h ⊢
    intro r hr; obtain ⟨D, hD, 𝒰, hsub, hBdd, hDisj, hR⟩ := h r hr
    refine ⟨D, hD, fun i ↦ if hi : i.val < Ordinal.natPart γ₁ + 1 then 𝒰 ⟨i.val, hi⟩ else ∅,
      fun i U hU ↦ by
        by_cases hi : i.val < Ordinal.natPart γ₁ + 1 <;> simp only [hi, ↓reduceDIte] at hU
        exacts [hsub ⟨i.val, hi⟩ U hU, hU.elim],
      fun i ↦ by
        by_cases hi : i.val < Ordinal.natPart γ₁ + 1 <;> simp only [hi, ↓reduceDIte]
        exacts [hBdd ⟨i.val, hi⟩, fun _ hU ↦ hU.elim],
      fun i ↦ by
        by_cases hi : i.val < Ordinal.natPart γ₁ + 1 <;> simp only [hi, ↓reduceDIte]
        exacts [hDisj ⟨i.val, hi⟩, Set.pairwise_empty _], ?_⟩
    have hunion : (⋃ i : Fin (Ordinal.natPart γ₂ + 1),
          ⋃₀ (if hi : i.val < Ordinal.natPart γ₁ + 1 then 𝒰 ⟨i.val, hi⟩ else ∅)) =
        ⋃ i : Fin (Ordinal.natPart γ₁ + 1), ⋃₀ (𝒰 i) := by
      ext x; simp only [mem_iUnion, mem_sUnion]; constructor
      · rintro ⟨i, U, hU, hx⟩; by_cases hi : i.val < Ordinal.natPart γ₁ + 1 <;>
          simp only [hi, ↓reduceDIte] at hU
        exacts [⟨⟨i.val, hi⟩, U, hU, hx⟩, hU.elim]
      · rintro ⟨i, U, hU, hx⟩
        exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hnat_le 1)⟩,
          U, by simpa [i.isLt] using hU, hx⟩
    dsimp only; rwa [hunion, ← hlim_eq]
  · have hne0 : Ordinal.limitPart γ₂ ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le hlim_lt)
    have hlim2 : Order.IsSuccLimit (Ordinal.limitPart γ₂) :=
      (Ordinal.limitPart_eq_zero_or_isSuccLimit γ₂).resolve_left hne0
    have hγ₁_lt : γ₁ < Ordinal.limitPart γ₂ := by
      have hadd : ∀ k : ℕ, Ordinal.limitPart γ₁ + (k : Ordinal.{0}) < Ordinal.limitPart γ₂ :=
        fun k ↦ Nat.rec (by simpa using hlim_lt)
          (fun _ ih ↦ by rw [Nat.cast_succ, ← add_assoc]; exact hlim2.succ_lt ih) k
      simpa [Ordinal.limitPart_add_natPart] using hadd (Ordinal.natPart γ₁)
    rw [hasCoasdimLESet_def]
    refine fun _ _ ↦ ⟨0, le_rfl, fun _ ↦ ∅, fun _ _ hU ↦ hU.elim, fun _ _ hU ↦ hU.elim,
      fun _ ↦ Set.pairwise_empty _, ?_⟩
    simp only [hne0, ↓reduceIte, sUnion_empty, iUnion_empty, sdiff_empty]
    exact ⟨γ₁, hγ₁_lt, h⟩

/-- Monotonicity of `Metric.HasCoasdimLE` in the ordinal bound `γ`. -/
theorem HasCoasdimLE.mono {X : Type*} [PseudoMetricSpace X] {γ₁ γ₂ : Ordinal.{0}}
    (h : HasCoasdimLE γ₁ X) (hγ : γ₁ ≤ γ₂) : HasCoasdimLE γ₂ X :=
  hasCoasdimLESet_mono_ord h hγ

/-- Monotonicity of `Metric.HasCoasdimLESet` under subset inclusion `A ⊆ B`. -/
theorem hasCoasdimLESet_mono_set {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {γ : Ordinal.{0}} (hB : HasCoasdimLESet B γ) (hAB : A ⊆ B) : HasCoasdimLESet A γ := by
  induction γ using WellFoundedLT.induction generalizing A B with
  | ind γ ih =>
    rw [hasCoasdimLESet_def] at hB ⊢
    intro r hr; obtain ⟨D, hD, 𝒰, _, hBdd, hDisj, hR⟩ := hB r hr
    refine ⟨D, hD, fun i ↦ (· ∩ A) '' 𝒰 i, ?_, ?_, ?_, ?_⟩
    · rintro i _ ⟨U, _, rfl⟩; exact inter_subset_right
    · rintro i _ ⟨U, hU, rfl⟩ x hx y hy; exact hBdd i U hU x hx.1 y hy.1
    · rintro i _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne x hx y hy
      exact hDisj i hU₁ hU₂ (fun h ↦ hne (congrArg (· ∩ A) h)) x hx.1 y hy.1
    · have hRsub : A \ ⋃ i, ⋃₀ ((· ∩ A) '' 𝒰 i) ⊆ B \ ⋃ i, ⋃₀ (𝒰 i) := by
        rintro x ⟨hxA, hxnot⟩; refine ⟨hAB hxA, fun hxin ↦ hxnot ?_⟩
        obtain ⟨i, U, hU, hxU⟩ := mem_iUnion.mp hxin
        exact mem_iUnion.mpr ⟨i, U ∩ A, ⟨U, hU, rfl⟩, hxU, hxA⟩
      dsimp only at hR ⊢; split_ifs at hR ⊢ with hlim
      · exact eq_empty_of_subset (hR ▸ hRsub) rfl
      · obtain ⟨β, hβlt, hRβ⟩ := hR
        exact ⟨β, hβlt, ih β (lt_of_lt_of_le hβlt (Ordinal.limitPart_le γ)) hRβ hRsub⟩

@[simp] theorem coasdimSet_empty (X : Type*) [PseudoMetricSpace X] :
    coasdimSet (∅ : Set X) = ⊥ := by simp [coasdimSet_def]

@[simp] theorem coasdimSet_eq_bot_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} :
    coasdimSet S = ⊥ ↔ S = ∅ := by
  rw [coasdimSet_def]; split_ifs with hS <;> simp [hS]

@[simp] theorem coasdim_eq_bot_iff (X : Type*) [PseudoMetricSpace X] :
    coasdim X = ⊥ ↔ IsEmpty X := by
  rw [coasdim_def, coasdimSet_eq_bot_iff, Set.univ_eq_empty_iff, isEmpty_iff]

/-- Galois characterization of `Metric.coasdimSet` below `(γ : WithBot (WithTop Ordinal.{0}))`. -/
@[simp] theorem coasdimSet_le_coe_iff {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {γ : Ordinal.{0}} :
    coasdimSet S ≤ ((γ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) ↔
      HasCoasdimLESet S γ := by
  rw [coasdimSet_def]; split_ifs with hS
  · subst hS; simp
  · rw [WithBot.coe_le_coe]; refine ⟨fun hle ↦ ?_, fun h ↦ sInf_le ⟨γ, h, rfl⟩⟩
    set T : Set Ordinal.{0} := {α : Ordinal.{0} | HasCoasdimLESet S α}
    by_cases hT : T.Nonempty
    · have hle_ord : ((sInf T : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
          sInf ((WithTop.some : Ordinal.{0} → WithTop Ordinal.{0}) '' T) := le_sInf <| by
        rintro _ ⟨α, hα, rfl⟩
        exact WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow T) hα)
      exact hasCoasdimLESet_mono_ord (csInf_mem hT) (WithTop.coe_le_coe.mp (hle_ord.trans hle))
    · rw [Set.not_nonempty_iff_eq_empty] at hT
      have himg : ((WithTop.some : Ordinal.{0} → WithTop Ordinal.{0}) '' T) = ∅ := by simp [hT]
      rw [himg, _root_.sInf_empty] at hle; exact ((WithTop.coe_lt_top γ).not_ge hle).elim

/-- Galois characterization of `Metric.coasdim` below `(γ : WithBot (WithTop Ordinal.{0}))`. -/
@[simp] theorem coasdim_le_coe_iff {X : Type*} [PseudoMetricSpace X] {γ : Ordinal.{0}} :
    coasdim X ≤ ((γ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) ↔
      HasCoasdimLE γ X := coasdimSet_le_coe_iff

/-- Strict upper-bound characterization of `Metric.coasdimSet` below `(γ : WithBot (WithTop
Ordinal.{0}))`. -/
theorem coasdimSet_lt_coe_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} {γ : Ordinal.{0}} :
    coasdimSet S < ((γ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) ↔
      S = ∅ ∨ ∃ β < γ, HasCoasdimLESet S β := by
  cases hc : coasdimSet S using WithBot.recBotCoe with
  | bot => simp [coasdimSet_eq_bot_iff.mp hc]
  | coe w =>
    cases w using WithTop.recTopCoe with
    | top =>
      refine iff_of_false (not_lt_of_ge (by simp)) ?_
      rintro (rfl | ⟨β, _, hβ⟩)
      · exact WithBot.coe_ne_bot (coasdimSet_empty X ▸ hc).symm
      · exact (WithTop.coe_lt_top β).not_ge
          (WithBot.coe_le_coe.mp (hc ▸ coasdimSet_le_coe_iff.mpr hβ))
    | coe α =>
      have hne : S ≠ ∅ := fun h ↦ WithBot.coe_ne_bot (hc.symm.trans (h ▸ coasdimSet_empty X))
      simp only [hne, false_or, WithBot.coe_lt_coe, WithTop.coe_lt_coe]
      refine ⟨fun hlt ↦ ⟨α, hlt, coasdimSet_le_coe_iff.mp (hc ▸ le_rfl)⟩, fun ⟨β, hβγ, hβ⟩ ↦ ?_⟩
      have hle := coasdimSet_le_coe_iff.mpr hβ
      rw [hc, WithBot.coe_le_coe, WithTop.coe_le_coe] at hle
      exact hle.trans_lt hβγ

/-- Strict upper-bound characterization of `Metric.coasdimSet` on nonempty subsets. -/
theorem coasdimSet_lt_coe_iff_of_nonempty {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) {γ : Ordinal.{0}} :
    coasdimSet S < ((γ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) ↔
      ∃ β < γ, HasCoasdimLESet S β := by
  rw [coasdimSet_lt_coe_iff, or_iff_right hS.ne_empty]

/-- Strict upper-bound characterization of `Metric.coasdim` on nonempty spaces. -/
theorem coasdim_lt_coe_iff {X : Type*} [PseudoMetricSpace X] [Nonempty X] {γ : Ordinal.{0}} :
    coasdim X < ((γ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) ↔
      ∃ β < γ, HasCoasdimLE β X := coasdimSet_lt_coe_iff_of_nonempty Set.univ_nonempty

@[simp] theorem coasdimSet_eq_top_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} :
    coasdimSet S = ⊤ ↔ ∀ γ : Ordinal.{0}, ¬ HasCoasdimLESet S γ := by
  rw [coasdimSet_def]; split_ifs with hS
  · subst hS; simp
  · rw [WithBot.coe_eq_top, sInf_eq_top]
    exact ⟨fun h γ hγ ↦ WithTop.coe_ne_top (h γ ⟨γ, hγ, rfl⟩),
      by rintro h _ ⟨γ, hγ, rfl⟩; exact (h γ hγ).elim⟩

@[simp] theorem coasdim_eq_top_iff (X : Type*) [PseudoMetricSpace X] :
    coasdim X = ⊤ ↔ ∀ γ : Ordinal.{0}, ¬ HasCoasdimLE γ X := coasdimSet_eq_top_iff

/-- Monotonicity of `Metric.coasdimSet` under subset inclusion `A ⊆ B`. -/
@[gcongr] theorem coasdimSet_mono {X : Type*} [PseudoMetricSpace X] {A B : Set X} (hAB : A ⊆ B) :
    coasdimSet A ≤ coasdimSet B := by
  by_cases hA : A = ∅
  · subst hA; simp
  · cases hB_top : coasdimSet B using WithBot.recBotCoe with
    | bot => exact (hA (eq_empty_of_subset hAB (coasdimSet_eq_bot_iff.mp hB_top))).elim
    | coe w =>
      cases w using WithTop.recTopCoe with
      | top => exact le_top
      | coe γ =>
        exact coasdimSet_le_coe_iff.mpr
          (hasCoasdimLESet_mono_set (coasdimSet_le_coe_iff.mp (hB_top ▸ le_rfl)) hAB)

/-- Isometric maps preserve and reflect `Metric.HasCoasdimLESet` on direct images. -/
theorem _root_.Isometry.hasCoasdimLESet_image_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) {A : Set X} {γ : Ordinal.{0}} :
    HasCoasdimLESet (f '' A) γ ↔ HasCoasdimLESet A γ := by
  induction γ using WellFoundedLT.induction generalizing A with
  | ind γ ih =>
    rw [hasCoasdimLESet_def, hasCoasdimLESet_def]
    constructor
    · intro h r hr; obtain ⟨D, hD, 𝒰, _, hBdd, hDisj, hR⟩ := h r hr
      refine ⟨D, hD, fun i ↦ (fun U ↦ A ∩ f ⁻¹' U) '' 𝒰 i,
        by rintro _ _ ⟨_, _, rfl⟩; exact inter_subset_left,
        by rintro i _ ⟨U, hU, rfl⟩ x hx y hy
           simpa only [hf.dist_eq] using hBdd i U hU (f x) hx.2 (f y) hy.2,
        by rintro i _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne x hx y hy
           simpa only [hf.dist_eq] using
             hDisj i hU₁ hU₂ (fun h ↦ hne (congrArg (fun U ↦ A ∩ f ⁻¹' U) h)) (f x) hx.2 (f y) hy.2,
        ?_⟩
      have hR_eq : f '' (A \ ⋃ i, ⋃₀ ((fun U ↦ A ∩ f ⁻¹' U) '' 𝒰 i)) =
          (f '' A) \ ⋃ i, ⋃₀ (𝒰 i) := by
        ext y; constructor
        · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩; refine ⟨mem_image_of_mem f ha, fun hin ↦ hnot ?_⟩
          obtain ⟨i, U, hU, hfaU⟩ := mem_iUnion.mp hin
          exact mem_iUnion.mpr ⟨i, A ∩ f ⁻¹' U, ⟨U, hU, rfl⟩, ha, hfaU⟩
        · rintro ⟨⟨a, ha, rfl⟩, hnot⟩; refine ⟨a, ⟨ha, fun hin ↦ hnot ?_⟩, rfl⟩
          obtain ⟨i, _, ⟨U, hU, rfl⟩, _, hfaU⟩ := mem_iUnion.mp hin
          exact mem_iUnion.mpr ⟨i, U, hU, hfaU⟩
      dsimp only at hR ⊢; split_ifs at hR ⊢ with hlim
      · rw [← hR_eq, Set.image_eq_empty] at hR; exact hR
      · obtain ⟨β, hβlt, hRβ⟩ := hR; rw [← hR_eq] at hRβ
        exact ⟨β, hβlt, (ih β (lt_of_lt_of_le hβlt (Ordinal.limitPart_le γ))).mp hRβ⟩
    · intro h r hr; obtain ⟨D, hD, 𝒰, hsub, hBdd, hDisj, hR⟩ := h r hr
      refine ⟨D, hD, fun i ↦ (f '' ·) '' 𝒰 i,
        by rintro i _ ⟨U, hU, rfl⟩; exact Set.image_mono (hsub i U hU),
        by rintro i _ ⟨U, hU, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
           simpa only [hf.dist_eq] using hBdd i U hU a ha b hb,
        by rintro i _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
           simpa only [hf.dist_eq] using
             hDisj i hU₁ hU₂ (fun h ↦ hne (congrArg (f '' ·) h)) a ha b hb, ?_⟩
      have hR_sub : (f '' A) \ ⋃ i, ⋃₀ ((f '' ·) '' 𝒰 i) ⊆ f '' (A \ ⋃ i, ⋃₀ (𝒰 i)) := by
        rintro y ⟨⟨a, ha, rfl⟩, hnot⟩; refine ⟨a, ⟨ha, fun hin ↦ hnot ?_⟩, rfl⟩
        obtain ⟨i, U, hU, haU⟩ := mem_iUnion.mp hin
        exact mem_iUnion.mpr ⟨i, f '' U, ⟨U, hU, rfl⟩, mem_image_of_mem f haU⟩
      dsimp only at hR ⊢; split_ifs at hR ⊢ with hlim
      · rw [hR, Set.image_empty] at hR_sub; exact eq_empty_of_subset hR_sub rfl
      · obtain ⟨β, hβlt, hRβ⟩ := hR
        exact ⟨β, hβlt, hasCoasdimLESet_mono_set
          ((ih β (lt_of_lt_of_le hβlt (Ordinal.limitPart_le γ))).mpr hRβ) hR_sub⟩

/-- Isometric image preservation of `Metric.coasdimSet`. -/
theorem _root_.Isometry.coasdimSet_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (A : Set X) : coasdimSet (f '' A) = coasdimSet A := by
  simp_rw [coasdimSet_def, Set.image_eq_empty, hf.hasCoasdimLESet_image_iff]

/-- Isometries are monotone with respect to `Metric.coasdim`: `coasdim X ≤ coasdim Y`. -/
theorem _root_.Isometry.coasdim_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) : coasdim X ≤ coasdim Y := by
  rw [coasdim_def, ← hf.coasdimSet_image Set.univ, coasdim_def]
  exact coasdimSet_mono (Set.subset_univ _)

/-- Subspace invariance of `Metric.HasCoasdimLESet`: `HasCoasdimLESet S γ ↔ HasCoasdimLE γ ↥S`. -/
theorem hasCoasdimLESet_subtype_iff {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {γ : Ordinal.{0}} : HasCoasdimLESet S γ ↔ HasCoasdimLE γ ↥S := by
  rw [hasCoasdimLE_def]; conv_lhs => rw [← Subtype.coe_image_univ S]
  exact isometry_subtypeVal.hasCoasdimLESet_image_iff

/-- Subspace invariance of `Metric.coasdimSet`: `coasdimSet S = coasdim ↥S`. -/
theorem coasdimSet_eq_coasdim_subtype {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    coasdimSet S = coasdim ↥S := by
  rw [coasdim_def]; conv_lhs => rw [← Subtype.coe_image_univ S]
  exact isometry_subtypeVal.coasdimSet_image Set.univ

/-- Equivalence between `HasCoasdimLE n X` and Gromov's `CoarseSpace.HasAsymptoticDimLE n X`
for finite ordinals `n : ℕ` (`remarkCOASDIMandASDIM`). -/
theorem hasCoasdimLE_natCast_iff_hasAsymptoticDimLE {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasCoasdimLE (n : Ordinal.{0}) X ↔
      @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X) := by
  rw [CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring, hasCoasdimLE_def,
    hasCoasdimLESet_def]
  have hn : Ordinal.natPart (n : Ordinal.{0}) = n := Ordinal.natPart_natCast n
  let e : Fin (Ordinal.natPart (n : Ordinal.{0}) + 1) ≃ Fin (n + 1) :=
    (Fin.castOrderIso (by rw [hn])).toEquiv
  simp only [Ordinal.limitPart_natCast, ↓reduceIte, Set.sdiff_eq_empty, hasMetricColoring_def,
    isCoverFamily_iff_univ_subset_iUnion]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨D, hD, 𝒰, _, hBdd, hDisj, hCov⟩ := h r hr
    exact ⟨D, hD, fun i ↦ 𝒰 (e.symm i), fun i ↦ hBdd (e.symm i), fun i ↦ hDisj (e.symm i),
      fun x hx ↦ let ⟨i, U, hU, hxU⟩ := mem_iUnion.mp (hCov hx)
        mem_iUnion.mpr ⟨⟨U, mem_iUnion.mpr ⟨e i, by simpa using hU⟩⟩, hxU⟩⟩
  · obtain ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ := h r hr
    exact ⟨D, hD, fun i ↦ 𝒰 (e i), fun _ _ _ _ _ ↦ mem_univ _, fun i ↦ hBdd (e i),
      fun i ↦ hDisj (e i), fun x hx ↦
        let ⟨⟨U, hU⟩, hxU⟩ := mem_iUnion.mp (hCov hx)
        let ⟨i, hi⟩ := mem_iUnion.mp hU
        mem_iUnion.mpr ⟨e.symm i, U, by simpa using hi, hxU⟩⟩

/-- Subset equivalence between `HasCoasdimLESet S n` and `CoarseSpace.HasAsymptoticDimLESet n S`
for finite ordinals `n : ℕ`. -/
theorem hasCoasdimLESet_natCast_iff_hasAsymptoticDimLESet {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] {S : Set X} :
    HasCoasdimLESet S (n : Ordinal.{0}) ↔
      @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoMetricSpace X) n S := by
  rw [hasCoasdimLESet_subtype_iff, hasCoasdimLE_natCast_iff_hasAsymptoticDimLE]
  have hsub : @Subtype.instCoarseSpace X (CoarseSpace.ofPseudoMetricSpace X) (fun x ↦ x ∈ S) =
      CoarseSpace.ofPseudoMetricSpace ↥S :=
    CoarseSpace.comap_subtype_ofPseudoMetricSpace_eq (fun x ↦ x ∈ S)
  rw [← hsub]
  exact (@CoarseSpace.hasAsymptoticDimLESet_iff_subtype X (CoarseSpace.ofPseudoMetricSpace X) n
    S).symm

private lemma merge_metric_colorings
    {X : Type*} [PseudoMetricSpace X] {r D₁ D₂ : ℝ} {n : ℕ}
    {𝒰₁ 𝒰₂ : Fin (n + 1) → Set (Set X)}
    (hr : 0 < r) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hB₁ : ∀ i, IsBoundedCover D₁ (𝒰₁ i)) (hDis₁ : ∀ i, IsScaleDisjointFamily r (𝒰₁ i))
    (hB₂ : ∀ i, IsBoundedCover D₂ (𝒰₂ i))
    (hDis₂ : ∀ i, IsScaleDisjointFamily (D₁ + 2 * r + 1) (𝒰₂ i)) :
    ∃ 𝒰 : Fin (n + 1) → Set (Set X),
      (∀ i, IsBoundedCover (D₂ + 2 * D₁ + 2 * r) (𝒰 i)) ∧
      (∀ i, IsScaleDisjointFamily r (𝒰 i)) ∧
      (∀ i, ∀ U ∈ 𝒰 i, U ⊆ (⋃₀ (𝒰₁ i)) ∪ (⋃₀ (𝒰₂ i))) ∧
      (⋃ i, ⋃₀ (𝒰₁ i)) ∪ (⋃ i, ⋃₀ (𝒰₂ i)) ⊆ ⋃ i, ⋃₀ (𝒰 i) := by
  let near : Set X → Set X → Prop := fun U V ↦ ∃ x ∈ U, ∃ y ∈ V, dist x y ≤ r
  let hasNear : Fin (n + 1) → Set X → Prop := fun i U ↦ ∃ V ∈ 𝒰₂ i, near U V
  let merge : Fin (n + 1) → Set X → Set X := fun i V ↦ V ∪ ⋃ (U ∈ 𝒰₁ i) (_ : near U V), U
  let 𝒰 : Fin (n + 1) → Set (Set X) := fun i ↦
    {U ∈ 𝒰₁ i | ¬ hasNear i U} ∪ {W : Set X | ∃ V ∈ 𝒰₂ i, W = merge i V}
  have hbridge : ∀ i V, V ∈ 𝒰₂ i → ∀ z ∈ merge i V, ∃ v ∈ V, dist z v ≤ D₁ + r := by
    intro i V _ z hz; rcases hz with hzV | hzU
    · exact ⟨z, hzV, by rw [dist_self]; linarith⟩
    · rcases mem_iUnion₂.mp hzU with ⟨U, hU, hmem⟩
      rcases mem_iUnion.mp hmem with ⟨⟨u, huU, v, hvV, huv⟩, hzU⟩
      exact ⟨v, hvV, (dist_triangle z u v).trans (add_le_add (hB₁ i U hU z hzU u huU) huv)⟩
  have hunique : ∀ i U, U ∈ 𝒰₁ i → ∀ V₁ ∈ 𝒰₂ i, ∀ V₂ ∈ 𝒰₂ i,
      near U V₁ → near U V₂ → V₁ = V₂ := by
    rintro i U hU V₁ hV₁ V₂ hV₂ ⟨u₁, hu₁U, v₁, hv₁V₁, h1⟩ ⟨u₂, hu₂U, v₂, hv₂V₂, h2⟩
    refine (hDis₂ i).eq_of_dist_le hV₁ hV₂ hv₁V₁ hv₂V₂ ?_
    calc dist v₁ v₂ ≤ dist v₁ u₁ + dist u₁ u₂ + dist u₂ v₂ := dist_triangle4 v₁ u₁ u₂ v₂
      _ = dist u₁ v₁ + dist u₁ u₂ + dist u₂ v₂ := by rw [dist_comm v₁ u₁]
      _ ≤ r + D₁ + r := add_le_add (add_le_add h1 (hB₁ i U hU u₁ hu₁U u₂ hu₂U)) h2
      _ ≤ D₁ + 2 * r + 1 := by linarith
  have hsep_unmerged : ∀ i U₁, U₁ ∈ 𝒰₁ i → ¬ hasNear i U₁ → ∀ V₂ ∈ 𝒰₂ i,
      ∀ z₁ ∈ U₁, ∀ z₂ ∈ merge i V₂, r < dist z₁ z₂ := by
    intro i U₁ hU₁ hnot₁ V₂ hV₂ z₁ hz₁ z₂ hz₂
    rcases hz₂ with hz₂V | hz₂U
    · by_contra hle; exact hnot₁ ⟨V₂, hV₂, z₁, hz₁, z₂, hz₂V, le_of_not_gt hle⟩
    · rcases mem_iUnion₂.mp hz₂U with ⟨U₂, hU₂, hmem⟩
      rcases mem_iUnion.mp hmem with ⟨hnear₂, hz₂U₂⟩
      exact hDis₁ i hU₁ hU₂ (fun h ↦ hnot₁ (h ▸ ⟨V₂, hV₂, hnear₂⟩)) z₁ hz₁ z₂ hz₂U₂
  refine ⟨𝒰, fun i W hW z₁ hz₁ z₂ hz₂ ↦ ?_, fun i W₁ hW₁ W₂ hW₂ hne z₁ hz₁ z₂ hz₂ ↦ ?_,
    fun i W hW ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hW with ⟨hW₁, _⟩ | ⟨V, hV, rfl⟩
    · exact (hB₁ i W hW₁ z₁ hz₁ z₂ hz₂).trans (by linarith)
    · obtain ⟨v₁, hv₁, hdv₁⟩ := hbridge i V hV z₁ hz₁
      obtain ⟨v₂, hv₂, hdv₂⟩ := hbridge i V hV z₂ hz₂
      calc dist z₁ z₂ ≤ dist z₁ v₁ + dist v₁ v₂ + dist v₂ z₂ := dist_triangle4 z₁ v₁ v₂ z₂
        _ = dist z₁ v₁ + dist v₁ v₂ + dist z₂ v₂ := by rw [dist_comm v₂ z₂]
        _ ≤ (D₁ + r) + D₂ + (D₁ + r) := add_le_add (add_le_add hdv₁ (hB₂ i V hV v₁ hv₁ v₂ hv₂)) hdv₂
        _ = D₂ + 2 * D₁ + 2 * r := by ring
  · rcases hW₁ with ⟨hU₁, hnot₁⟩ | ⟨V₁, hV₁, rfl⟩ <;>
      rcases hW₂ with ⟨hU₂, hnot₂⟩ | ⟨V₂, hV₂, rfl⟩
    · exact hDis₁ i hU₁ hU₂ hne z₁ hz₁ z₂ hz₂
    · exact hsep_unmerged i W₁ hU₁ hnot₁ V₂ hV₂ z₁ hz₁ z₂ hz₂
    · rw [dist_comm]; exact hsep_unmerged i W₂ hU₂ hnot₂ V₁ hV₁ z₂ hz₂ z₁ hz₁
    · have hneV : V₁ ≠ V₂ := fun h ↦ hne (congrArg (merge i) h)
      rcases hz₁ with hz₁V | hz₁U <;> rcases hz₂ with hz₂V | hz₂U
      · exact lt_of_lt_of_le (by linarith) (hDis₂ i hV₁ hV₂ hneV z₁ hz₁V z₂ hz₂V).le
      · obtain ⟨v₂, hv₂, hdv₂⟩ := hbridge i V₂ hV₂ z₂ (Or.inr hz₂U)
        have hsep := hDis₂ i hV₁ hV₂ hneV z₁ hz₁V v₂ hv₂; linarith [dist_triangle z₁ z₂ v₂]
      · obtain ⟨v₁, hv₁, hdv₁⟩ := hbridge i V₁ hV₁ z₁ (Or.inr hz₁U)
        have hsep := hDis₂ i hV₁ hV₂ hneV v₁ hv₁ z₂ hz₂V
        rw [dist_comm z₁ v₁] at hdv₁; linarith [dist_triangle v₁ z₁ z₂]
      · rcases mem_iUnion₂.mp hz₁U with ⟨U₁, hU₁, hmem₁⟩; rcases mem_iUnion.mp hmem₁ with ⟨hn₁, h1⟩
        rcases mem_iUnion₂.mp hz₂U with ⟨U₂, hU₂, hmem₂⟩; rcases mem_iUnion.mp hmem₂ with ⟨hn₂, h2⟩
        exact hDis₁ i hU₁ hU₂
          (fun h ↦ hneV (hunique i U₁ hU₁ V₁ hV₁ V₂ hV₂ hn₁ (h ▸ hn₂))) z₁ h1 z₂ h2
  · rcases hW with ⟨hW₁, _⟩ | ⟨V, hV, rfl⟩
    · exact subset_union_of_subset_left (subset_sUnion_of_mem hW₁) _
    · exact union_subset (subset_union_of_subset_right (subset_sUnion_of_mem hV) _)
        (iUnion₂_subset fun U hU ↦ iUnion_subset fun _ ↦
          subset_union_of_subset_left (subset_sUnion_of_mem hU) _)
  · rcases hx with hx₁ | hx₂
    · obtain ⟨i, U, hU, hxU⟩ := mem_iUnion.mp hx₁
      by_cases hnear : hasNear i U
      · obtain ⟨V, hV, hUV⟩ := hnear
        exact mem_iUnion.mpr ⟨i, merge i V, Or.inr ⟨V, hV, rfl⟩,
          Or.inr (mem_iUnion₂.mpr ⟨U, hU, mem_iUnion.mpr ⟨hUV, hxU⟩⟩)⟩
      · exact mem_iUnion.mpr ⟨i, U, Or.inl ⟨hU, hnear⟩, hxU⟩
    · obtain ⟨i, V, hV, hxV⟩ := mem_iUnion.mp hx₂
      exact mem_iUnion.mpr ⟨i, merge i V, Or.inr ⟨V, hV, rfl⟩, Or.inl hxV⟩

/-- **Wu--Zhu binary union theorem** (`asdimunion`, `HasCoasdimLESet` form):
`HasCoasdimLESet A γ₁ → HasCoasdimLESet B γ₂ → HasCoasdimLESet (A ∪ B) (max γ₁ γ₂)`. -/
theorem HasCoasdimLESet.union {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {γ₁ γ₂ : Ordinal.{0}} (hA : HasCoasdimLESet A γ₁) (hB : HasCoasdimLESet B γ₂) :
    HasCoasdimLESet (A ∪ B) (max γ₁ γ₂) := by
  have haux : ∀ (γ : Ordinal.{0}) {A B : Set X},
      HasCoasdimLESet A γ → HasCoasdimLESet B γ → HasCoasdimLESet (A ∪ B) γ := by
    intro γ; induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro A B hA' hB'; rw [hasCoasdimLESet_def] at hA' hB' ⊢; intro r hr
      obtain ⟨D₁, hD₁, 𝒰₁, hsub₁, hB₁, hDis₁, hR₁⟩ := hA' r hr
      obtain ⟨D₂, hD₂, 𝒰₂, hsub₂, hB₂, hDis₂, hR₂⟩ := hB' (D₁ + 2 * r + 1) (by positivity)
      obtain ⟨𝒰, hB, hDis, hsub_cov, hcov⟩ := merge_metric_colorings hr hD₁ hD₂ hB₁ hDis₁ hB₂ hDis₂
      refine ⟨D₂ + 2 * D₁ + 2 * r, by positivity, 𝒰, fun i U hU ↦ (hsub_cov i U hU).trans
        (union_subset (sUnion_subset fun _ h ↦ (hsub₁ i _ h).trans subset_union_left)
          (sUnion_subset fun _ h ↦ (hsub₂ i _ h).trans subset_union_right)), hB, hDis, ?_⟩
      have hRsub : (A ∪ B) \ ⋃ i, ⋃₀ (𝒰 i) ⊆
          (A \ ⋃ i, ⋃₀ (𝒰₁ i)) ∪ (B \ ⋃ i, ⋃₀ (𝒰₂ i)) := by
        rintro x ⟨hxA | hxB, hxnot⟩
        · exact Or.inl ⟨hxA, fun hin ↦ hxnot (hcov (Or.inl hin))⟩
        · exact Or.inr ⟨hxB, fun hin ↦ hxnot (hcov (Or.inr hin))⟩
      dsimp only at hR₁ hR₂ ⊢; split_ifs at hR₁ hR₂ ⊢ with hlim
      · rw [hR₁, hR₂, union_self] at hRsub; exact eq_empty_of_subset hRsub rfl
      · obtain ⟨β₁, hβ₁lt, hR₁β⟩ := hR₁; obtain ⟨β₂, hβ₂lt, hR₂β⟩ := hR₂
        have hβlt : max β₁ β₂ < Ordinal.limitPart γ := max_lt hβ₁lt hβ₂lt
        exact ⟨max β₁ β₂, hβlt, hasCoasdimLESet_mono_set
          (ih (max β₁ β₂) (lt_of_lt_of_le hβlt (Ordinal.limitPart_le γ))
            (hasCoasdimLESet_mono_ord hR₁β (le_max_left _ _))
            (hasCoasdimLESet_mono_ord hR₂β (le_max_right _ _))) hRsub⟩
  exact haux (max γ₁ γ₂)
    (hasCoasdimLESet_mono_ord hA (le_max_left _ _))
    (hasCoasdimLESet_mono_ord hB (le_max_right _ _))

/-- Exact binary union formula for `Metric.coasdimSet`. -/
@[simp] theorem coasdimSet_union {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    coasdimSet (A ∪ B) = max (coasdimSet A) (coasdimSet B) := by
  refine le_antisymm ?_
    (max_le (coasdimSet_mono subset_union_left) (coasdimSet_mono subset_union_right))
  cases hA : coasdimSet A using WithBot.recBotCoe with
  | bot => rw [coasdimSet_eq_bot_iff.mp hA, empty_union, max_eq_right bot_le]
  | coe wA =>
    cases wA using WithTop.recTopCoe with
    | top => simp
    | coe γ₁ =>
      cases hB : coasdimSet B using WithBot.recBotCoe with
      | bot => rw [coasdimSet_eq_bot_iff.mp hB, union_empty, max_eq_left bot_le, hA]
      | coe wB =>
        cases wB using WithTop.recTopCoe with
        | top => simp
        | coe γ₂ =>
          have hA' : HasCoasdimLESet A γ₁ := coasdimSet_le_coe_iff.mp (hA ▸ le_rfl)
          have hB' : HasCoasdimLESet B γ₂ := coasdimSet_le_coe_iff.mp (hB ▸ le_rfl)
          have hm : max (((γ₁ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})))
              ((γ₂ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) =
              (((max γ₁ γ₂ : Ordinal.{0}) : WithTop Ordinal.{0}) :
                WithBot (WithTop Ordinal.{0})) := by
            rw [← WithBot.coe_max, ← WithTop.coe_max]
          rw [hm, coasdimSet_le_coe_iff]; exact hA'.union hB'

/-- Finite indexed union formula for `Metric.coasdimSet`. -/
theorem coasdimSet_biUnion_finset {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι)
    (A : ι → Set X) : coasdimSet (⋃ i ∈ s, A i) = s.sup (fun i ↦ coasdimSet (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.set_biUnion_insert, coasdimSet_union, Finset.sup_insert, ih]

/-- Finite-type indexed union formula for `Metric.coasdimSet`. -/
theorem coasdimSet_iUnion_finite {X ι : Type*} [PseudoMetricSpace X] [Finite ι]
    (A : ι → Set X) : coasdimSet (⋃ i, A i) = ⨆ i, coasdimSet (A i) := by
  have hfin := Fintype.ofFinite ι
  have h1 : (⋃ i, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i := by simp
  rw [h1, coasdimSet_biUnion_finset]
  exact le_antisymm (Finset.sup_le fun i _ ↦ le_iSup (fun j ↦ coasdimSet (A j)) i)
    (iSup_le fun i ↦ Finset.le_sup (f := fun j ↦ coasdimSet (A j)) (Finset.mem_univ i))

end ComplementaryFiniteAsymptoticDimension
end Metric

namespace Borst
section DerivativeBound

/-- If every `(k + 1)`-element Borst derivative `Borst.deriv M σ` has Borst ordinal strictly below
a positive ordinal `lam`, then `Borst.ord M ≤ lam + k`. -/
theorem ord_le_add_nat_of_forall_deriv_lt {L : Type*} {M : Set (Finset L)} {lam : Ordinal}
    (hlam : 0 < lam) (k : ℕ)
    (h : ∀ σ : Finset L, σ.card = k + 1 → ord (deriv M σ) < (lam : WithTop Ordinal)) :
    ord M ≤ ((lam + (k : Ordinal) : Ordinal) : WithTop Ordinal) := by
  induction k generalizing M with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact ord_le_of_forall_deriv_lt fun a ↦ h {a} (Finset.card_singleton a)
  | succ k ih =>
    refine ord_le_of_forall_deriv_lt fun a ↦ ?_
    have hM' : ∀ τ : Finset L, τ.card = k + 1 →
        ord (deriv (deriv M {a}) τ) < (lam : WithTop Ordinal) := by
      intro τ hτ; by_cases ha : a ∈ τ
      · rw [deriv_deriv_eq_empty M (fun hdis ↦ Finset.disjoint_singleton_left.mp hdis ha),
          ord_empty]
        exact WithTop.coe_pos.mpr hlam
      · have hdis : Disjoint ({a} : Finset L) τ := Finset.disjoint_singleton_left.mpr ha
        rw [deriv_deriv_of_disjoint M hdis]
        exact h (Finset.disjUnion {a} τ hdis)
          (by rw [Finset.card_disjUnion, Finset.card_singleton, hτ, add_comm])
    have hlt : ((lam + (k : Ordinal) : Ordinal) : WithTop Ordinal) <
        ((lam + ((k + 1 : ℕ) : Ordinal) : Ordinal) : WithTop Ordinal) := by
      rw [WithTop.coe_lt_coe, Nat.cast_succ, ← add_assoc]; exact lt_add_one _
    exact (ih hM').trans_lt hlt

end DerivativeBound
end Borst

namespace Metric

section Comparison

/-- **Comparison theorem** (`lemrelation`, subset form):
`HasCoasdimLESet S γ → trasdimSet S ≤ (γ : WithTop Ordinal.{0})`. -/
theorem HasCoasdimLESet.trasdimSet_le {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {γ : Ordinal.{0}} (h : HasCoasdimLESet S γ) :
    trasdimSet S ≤ (γ : WithTop Ordinal.{0}) := by
  induction γ using WellFoundedLT.induction generalizing S with
  | ind γ ih =>
    by_cases hlim : Ordinal.limitPart γ = 0
    · have hγ_eq : γ = (Ordinal.natPart γ : Ordinal.{0}) := by
        conv_lhs => rw [← Ordinal.limitPart_add_natPart γ, hlim, zero_add]
      rw [hγ_eq, WithTop.coe_natCast, trasdimSet_def, Borst.ord_le_nat_iff]
      intro σ hσ _; by_contra hlt
      have hcard : Ordinal.natPart γ + 1 ≤ σ.card := by omega
      rw [mem_trasdimFamilySet_iff_no_ambient] at hσ; rw [hasCoasdimLESet_def] at h
      let r : ℝ := (σ.sup id : ℕ) + 1
      obtain ⟨D, hD, 𝒰, _, hBdd, hDisj, hR⟩ := h r (by positivity)
      simp only [hlim, ↓reduceIte, Set.sdiff_eq_empty] at hR
      let e : Fin (Ordinal.natPart γ + 1) → σ := fun i ↦ σ.equivFin.symm (Fin.castLE hcard i)
      have he_inj : Function.Injective e :=
        σ.equivFin.symm.injective.comp (Fin.castLE_injective hcard)
      classical
      let 𝒱 : σ → Set (Set X) := fun j ↦ if hj : ∃ i, e i = j then 𝒰 hj.choose else ∅
      refine hσ.2 ⟨D, hD, 𝒱, ?_, ?_, ?_⟩
      · intro j; dsimp only [𝒱]; split_ifs with hj
        exacts [hBdd hj.choose, fun _ hU ↦ hU.elim]
      · intro j; dsimp only [𝒱]; split_ifs with hj
        · have hjr : (j.val : ℝ) ≤ r := by
            have hle : (j.val : ℝ) ≤ (σ.sup id : ℕ) := by
                exact_mod_cast Finset.le_sup (f := id) j.property
            linarith
          exact (hDisj hj.choose).anti_radius hjr
        · exact Set.pairwise_empty _
      · intro x hx; obtain ⟨i, U, hU, hxU⟩ := mem_iUnion.mp (hR hx)
        have hji : ∃ i', e i' = e i := ⟨i, rfl⟩
        refine mem_iUnion.mpr ⟨e i, U, ?_, hxU⟩
        simp only [𝒱, hji, ↓reduceDIte]; convert hU; exact he_inj hji.choose_spec
    · have hpos : 0 < Ordinal.limitPart γ := bot_lt_iff_ne_bot.mpr hlim
      rw [← Ordinal.limitPart_add_natPart γ, trasdimSet_def]
      refine Borst.ord_le_add_nat_of_forall_deriv_lt hpos (Ordinal.natPart γ) fun σ hσcard ↦ ?_
      rw [hasCoasdimLESet_def] at h
      let r : ℝ := (σ.sup id : ℕ) + 1
      obtain ⟨D, hD, 𝒰, _, hBdd, hDisj, hR⟩ := h r (by positivity)
      simp only [hlim, ↓reduceIte] at hR; obtain ⟨β, hβlt, hRβ⟩ := hR
      have hderiv : Borst.deriv (trasdimFamilySet S) σ ⊆
          trasdimFamilySet (S \ ⋃ i, ⋃₀ (𝒰 i)) := by
        intro τ hτ; rw [Borst.mem_deriv] at hτ; obtain ⟨hτne, hdis, hmem⟩ := hτ
        rw [mem_trasdimFamilySet_iff_no_ambient] at hmem ⊢
        refine ⟨hτne, fun ⟨D_R, hDR, 𝒱, hBR, hDisR, hCovR⟩ ↦ hmem.2 ?_⟩
        let e : σ ≃ Fin (Ordinal.natPart γ + 1) :=
          σ.equivFin.trans (Fin.castOrderIso hσcard).toEquiv
        classical
        let 𝒲 : ↥(τ.disjUnion σ hdis) → Set (Set X) := fun k ↦
          if hk : k.val ∈ σ then 𝒰 (e ⟨k.val, hk⟩)
          else 𝒱 ⟨k.val, (Finset.mem_disjUnion.mp k.property).resolve_right hk⟩
        refine ⟨max D D_R, le_max_of_le_left hD, 𝒲, ?_, ?_, ?_⟩
        · intro k; dsimp only [𝒲]; split_ifs with hk
          exacts [(hBdd _).mono_bound (le_max_left _ _), (hBR _).mono_bound (le_max_right _ _)]
        · intro k; dsimp only [𝒲]; split_ifs with hk
          · have hkr : (k.val : ℝ) ≤ r := by
              have hle : (k.val : ℝ) ≤ (σ.sup id : ℕ) := by
                  exact_mod_cast Finset.le_sup (f := id) hk
              linarith
            exact (hDisj _).anti_radius hkr
          · exact hDisR _
        · intro x hx; by_cases hxin : x ∈ ⋃ i, ⋃₀ (𝒰 i)
          · obtain ⟨i, U, hU, hxU⟩ := mem_iUnion.mp hxin
            let k₀ := e.symm i
            exact mem_iUnion.mpr ⟨⟨k₀.val, Finset.mem_disjUnion.mpr (Or.inr k₀.property)⟩, U,
              by
                dsimp only [𝒲]
                rw [dite_eq_left k₀.property]
                simpa [k₀] using hU,
              hxU⟩
          · obtain ⟨j, U, hU, hxU⟩ := mem_iUnion.mp (hCovR ⟨hx, hxin⟩)
            have hjnot : j.val ∉ σ := Finset.disjoint_left.mp hdis j.property
            exact mem_iUnion.mpr ⟨⟨j.val, Finset.mem_disjUnion.mpr (Or.inl j.property)⟩, U,
              by
                dsimp only [𝒲]
                rw [dite_eq_right hjnot]
                exact hU,
              hxU⟩
      exact ((Borst.ord_mono hderiv).trans
        (ih β (lt_of_lt_of_le hβlt (Ordinal.limitPart_le γ)) hRβ)).trans_lt
        (WithTop.coe_lt_coe.mpr hβlt)

/-- **Comparison theorem** (`lemrelation`, global predicate form):
`HasCoasdimLE γ X → trasdim X ≤ (γ : WithTop Ordinal.{0})`. -/
theorem HasCoasdimLE.trasdim_le {X : Type*} [PseudoMetricSpace X] {γ : Ordinal.{0}}
    (h : HasCoasdimLE γ X) : trasdim X ≤ (γ : WithTop Ordinal.{0}) :=
  HasCoasdimLESet.trasdimSet_le h

/-- **Comparison theorem** (`lemrelation`, subset rank form): for any nonempty subset `S ⊆ X`,
`(trasdimSet S : WithBot (WithTop Ordinal.{0})) ≤ coasdimSet S`. -/
theorem trasdimSet_le_coasdimSet {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) :
    (trasdimSet S : WithBot (WithTop Ordinal.{0})) ≤ coasdimSet S := by
  cases hc : coasdimSet S using WithBot.recBotCoe with
  | bot => exact (hS.ne_empty (coasdimSet_eq_bot_iff.mp hc)).elim
  | coe w =>
    cases w using WithTop.recTopCoe with
    | top => exact le_top
    | coe γ =>
      rw [WithBot.coe_le_coe]
      exact (coasdimSet_le_coe_iff.mp (hc ▸ le_rfl)).trasdimSet_le

/-- **Comparison theorem** (`lemrelation`, global rank form): on any nonempty pseudometric space
`X`, `(trasdim X : WithBot (WithTop Ordinal.{0})) ≤ coasdim X`. -/
theorem trasdim_le_coasdim (X : Type*) [PseudoMetricSpace X] [Nonempty X] :
    (trasdim X : WithBot (WithTop Ordinal.{0})) ≤ coasdim X :=
  trasdimSet_le_coasdimSet Set.univ_nonempty

end Comparison
end Metric

namespace CoarseSpace
section SeparatedUnion

/-- **Bell--Dranishnikov Separated Union Theorem** (`[BD]` Theorem 25):
if `X = ⋃ i, Y i` and for every `r > 0` there is an exception set `Y₀ ⊆ X` with
`asdim(Y₀) ≤ n` such that the remaining pieces `Y i \ Y₀` are pairwise `r`-separated and each
admits a uniformly `D`-bounded `r`-disjoint `(n + 1)`-coloring, then `asdim(X) ≤ n`. -/
theorem hasAsymptoticDimLE_of_separated_union {X ι : Type*} [PseudoMetricSpace X]
    {Y : ι → Set X} (hCov : (⋃ i, Y i) = Set.univ) (n : ℕ)
    (h : ∀ r : ℝ, 0 < r → ∃ Y₀ : Set X,
      @HasAsymptoticDimLESet X (ofPseudoMetricSpace X) n Y₀ ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : ι → Fin (n + 1) → Set (Set X),
        (∀ i c, Metric.IsBoundedCover D (𝒰 i c)) ∧
        (∀ i c, Metric.IsScaleDisjointFamily r (𝒰 i c)) ∧
        (∀ i, Y i \ Y₀ ⊆ ⋃ c, ⋃₀ (𝒰 i c)) ∧
        Pairwise fun i j ↦ ∀ x ∈ Y i \ Y₀, ∀ y ∈ Y j \ Y₀, r < dist x y) :
    @HasAsymptoticDimLE n X (ofPseudoMetricSpace X) := by
  rw [hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring]
  intro r hr; obtain ⟨Y₀, hY₀, D, hD, 𝒰, hBdd, hDisj, hSub, hPair⟩ := h r hr
  let 𝒱 : Fin (n + 1) → Set (Set X) := fun c ↦ ⋃ i : ι, (· ∩ (Y i \ Y₀)) '' 𝒰 i c
  have hBdd𝒱 : ∀ c, Metric.IsBoundedCover D (𝒱 c) := by
    rintro c W hW x hx y hy; obtain ⟨i, U, hU, rfl⟩ := mem_iUnion.mp hW
    exact hBdd i c U hU x hx.1 y hy.1
  have hDisj𝒱 : ∀ c, Metric.IsScaleDisjointFamily r (𝒱 c) := by
    intro c W₁ hW₁ W₂ hW₂ hne x hx y hy
    obtain ⟨i₁, U₁, hU₁, rfl⟩ := mem_iUnion.mp hW₁; obtain ⟨i₂, U₂, hU₂, rfl⟩ := mem_iUnion.mp hW₂
    by_cases hi : i₁ = i₂
    · subst hi
      exact hDisj i₁ c hU₁ hU₂ (fun heq ↦ hne (congrArg (· ∩ (Y i₁ \ Y₀)) heq)) x hx.1 y hy.1
    · exact hPair hi x hx.2 y hy.2
  have hCov𝒱 : Y₀ᶜ ⊆ ⋃ c, ⋃₀ (𝒱 c) := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hCov ▸ mem_univ x)
    obtain ⟨c, U, hU, hxU⟩ := mem_iUnion.mp (hSub i ⟨hxi, hx⟩)
    exact mem_iUnion.mpr ⟨c, U ∩ (Y i \ Y₀), mem_iUnion.mpr ⟨i, U, hU, rfl⟩, hxU, hxi, hx⟩
  have hY₀_sub : @HasAsymptoticDimLE n ↥Y₀ (ofPseudoMetricSpace ↥Y₀) := by
    rw [← CoarseSpace.comap_subtype_ofPseudoMetricSpace_eq (fun x ↦ x ∈ Y₀)]
    exact (@hasAsymptoticDimLESet_iff_subtype X (ofPseudoMetricSpace X) n Y₀).mp hY₀
  obtain ⟨D₀, hD₀, 𝒲₀, hBdd𝒲₀, hDisj𝒲₀, hCov𝒲₀⟩ :=
    hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring.mp hY₀_sub (D + 2 * r + 1) (by positivity)
  let 𝒲 : Fin (n + 1) → Set (Set X) := fun c ↦ ((Subtype.val : ↥Y₀ → X) '' ·) '' 𝒲₀ c
  have hBdd𝒲 : ∀ c, Metric.IsBoundedCover D₀ (𝒲 c) := by
    rintro c _ ⟨U, hU, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hBdd𝒲₀ c U hU a ha b hb
  have hDisj𝒲 : ∀ c, Metric.IsScaleDisjointFamily (D + 2 * r + 1) (𝒲 c) := by
    rintro c _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hDisj𝒲₀ c hU₁ hU₂ (fun h ↦ hne (congrArg ((Subtype.val : ↥Y₀ → X) '' ·) h)) a ha b hb
  obtain ⟨𝒞, hBdd𝒞, hDisj𝒞, _, hCov𝒞⟩ :=
    Metric.merge_metric_colorings hr hD hD₀ hBdd𝒱 hDisj𝒱 hBdd𝒲 hDisj𝒲
  refine ⟨D₀ + 2 * D + 2 * r, by positivity, 𝒞, hBdd𝒞, hDisj𝒞, ?_⟩
  rw [Metric.isCoverFamily_iff_univ_subset_iUnion]; intro x _
  have hx_cov : x ∈ (⋃ c, ⋃₀ (𝒱 c)) ∪ (⋃ c, ⋃₀ (𝒲 c)) := by
    by_cases hx : x ∈ Y₀
    · rw [Metric.isCoverFamily_iff_univ_subset_iUnion] at hCov𝒲₀
      obtain ⟨⟨U, hU⟩, hxU⟩ := mem_iUnion.mp (hCov𝒲₀ (mem_univ (⟨x, hx⟩ : ↥Y₀)))
      obtain ⟨c, hc⟩ := mem_iUnion.mp hU
      exact Or.inr (mem_iUnion.mpr ⟨c, Subtype.val '' U, ⟨U, hc, rfl⟩, ⟨⟨x, hx⟩, hxU, rfl⟩⟩)
    · exact Or.inl (hCov𝒱 hx)
  obtain ⟨c, U, hU, hxU⟩ := mem_iUnion.mp (hCov𝒞 hx_cov)
  exact mem_iUnion.mpr ⟨⟨U, mem_iUnion.mpr ⟨c, hU⟩⟩, hxU⟩

end SeparatedUnion
end CoarseSpace

namespace Metric
section SeparatedUnionAndBoundedDefect

/-- Complementary-finite asymptotic dimension version of Bell--Dranishnikov's separated-union
theorem (`[BD]` Theorem 25). -/
theorem hasCoasdimLE_of_separated_union {X ι : Type*} [PseudoMetricSpace X]
    {Y : ι → Set X} (hCov : (⋃ i, Y i) = Set.univ) (n : ℕ)
    (h : ∀ r : ℝ, 0 < r → ∃ Y₀ : Set X,
      HasCoasdimLESet Y₀ (n : Ordinal.{0}) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∃ 𝒰 : ι → Fin (n + 1) → Set (Set X),
        (∀ i c, IsBoundedCover D (𝒰 i c)) ∧
        (∀ i c, IsScaleDisjointFamily r (𝒰 i c)) ∧
        (∀ i, Y i \ Y₀ ⊆ ⋃ c, ⋃₀ (𝒰 i c)) ∧
        Pairwise fun i j ↦ ∀ x ∈ Y i \ Y₀, ∀ y ∈ Y j \ Y₀, r < dist x y) :
    HasCoasdimLE (n : Ordinal.{0}) X := by
  refine hasCoasdimLE_natCast_iff_hasAsymptoticDimLE.mpr
    (CoarseSpace.hasAsymptoticDimLE_of_separated_union hCov n fun r hr ↦ ?_)
  obtain ⟨Y₀, hY₀, rest⟩ := h r hr
  exact ⟨Y₀, hasCoasdimLESet_natCast_iff_hasAsymptoticDimLESet.mp hY₀, rest⟩

private noncomputable def defectInterval (M δ : ℝ) (c : ℕ) (q : ℤ × Bool) : Set ℝ :=
  if q.2 then Set.Icc (M * (q.1 : ℝ) - (c : ℝ) * δ) (M * (q.1 : ℝ) + (c : ℝ) * δ)
  else Set.Icc (M * (q.1 : ℝ) + ((c : ℝ) + 1) * δ) (M * ((q.1 : ℝ) + 1) - ((c : ℝ) + 1) * δ)

private lemma abs_sub_le_of_mem_defectInterval {M δ : ℝ} {n : ℕ} {c : Fin (n + 1)} {q : ℤ × Bool}
    (hδ : 0 < δ) (hbound : 2 * (n + 1 : ℝ) * δ ≤ M)
    {x y : ℝ} (hx : x ∈ defectInterval M δ c.val q) (hy : y ∈ defectInterval M δ c.val q) :
    |x - y| ≤ M := by
  have htop : 2 * ((c.val : ℝ) + 1) * δ ≤ M :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast c.isLt) zero_le_two) hδ.le).trans hbound
  cases hb : q.2 <;>
    simp only [defectInterval, hb, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hx hy <;>
    rw [abs_le] <;> constructor <;> nlinarith

private lemma defect_sep_same_bool {M δ : ℝ} {n : ℕ} {c : Fin (n + 1)} {b : Bool}
    {k₁ k₂ : ℤ} (hδ : 0 < δ) (hbound : 2 * (n + 1 : ℝ) * δ ≤ M) (hne : k₁ ≠ k₂)
    {x y : ℝ} (hx : x ∈ defectInterval M δ c.val (k₁, b)) (hy : y ∈ defectInterval M δ c.val
        (k₂, b)) :
    δ ≤ |x - y| := by
  have htop : 2 * ((c.val : ℝ) + 1) * δ ≤ M :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast c.isLt) zero_le_two) hδ.le).trans hbound
  have hM0 : 0 ≤ M := by nlinarith
  wlog hlt : k₁ < k₂ generalizing k₁ k₂ x y
  · rw [abs_sub_comm]; exact this hne.symm hy hx (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hMk : M * ((k₁ : ℝ) + 1) ≤ M * (k₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.mpr hlt) hM0
  cases b <;> simp only [defectInterval, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hx hy
  · exact (show δ ≤ y - x by nlinarith).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (show δ ≤ y - x by nlinarith).trans (by rw [abs_sub_comm]; exact le_abs_self _)

private lemma defect_sep_of_ne {M δ : ℝ} {n : ℕ} {c : Fin (n + 1)} {q₁ q₂ : ℤ × Bool}
    (hδ : 0 < δ) (hbound : 2 * (n + 1 : ℝ) * δ ≤ M) (hne : q₁ ≠ q₂)
    {x y : ℝ} (hx : x ∈ defectInterval M δ c.val q₁) (hy : y ∈ defectInterval M δ c.val q₂) :
    δ ≤ |x - y| := by
  have htop : 2 * ((c.val : ℝ) + 1) * δ ≤ M :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast c.isLt) zero_le_two) hδ.le).trans hbound
  have hM0 : 0 ≤ M := by nlinarith
  have htf : ∀ k₁ k₂ : ℤ, ∀ u v : ℝ, u ∈ defectInterval M δ c.val (k₁, true) →
      v ∈ defectInterval M δ c.val (k₂, false) → δ ≤ |u - v| := by
    intro k₁ k₂ u v hu hv
    simp only [defectInterval, ↓reduceIte, Bool.false_eq_true, mem_Icc] at hu hv
    rcases le_or_gt k₁ k₂ with hle | hgt
    · have hMk : M * (k₁ : ℝ) ≤ M * (k₂ : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hM0
      exact (show δ ≤ v - u by linarith).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hMk : M * ((k₂ : ℝ) + 1) ≤ M * (k₁ : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.mpr hgt) hM0
      exact (show δ ≤ u - v by linarith).trans (le_abs_self _)
  rcases q₁ with ⟨k₁, b₁⟩; rcases q₂ with ⟨k₂, b₂⟩
  cases b₁ <;> cases b₂
  · exact defect_sep_same_bool hδ hbound (fun h ↦ hne (by subst h; rfl)) hx hy
  · rw [abs_sub_comm]; exact htf k₂ k₁ y x hy hx
  · exact htf k₁ k₂ x y hx hy
  · exact defect_sep_same_bool hδ hbound (fun h ↦ hne (by subst h; rfl)) hx hy

private noncomputable def defectDist (M t : ℝ) : ℝ :=
  min (t - M * (⌊t / M⌋ : ℝ)) (M * ((⌊t / M⌋ : ℝ) + 1) - t)

private lemma defectDist_eq_zero_of_dvd {p : ℕ} {z : ℤ} (hdvd : ((2 ^ p : ℕ) : ℤ) ∣ z) :
    defectDist ((2 : ℝ) ^ p) (z : ℝ) = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hz : (z : ℝ) = (2 : ℝ) ^ p * (q : ℝ) := by exact_mod_cast hq
  have hfl : ⌊(z : ℝ) / (2 : ℝ) ^ p⌋ = q := by
    rw [hz, mul_div_cancel_left₀ _ (by positivity), Int.floor_intCast]
  dsimp only [defectDist]; rw [hfl, hz, sub_self, min_eq_left]; ring_nf; positivity

private lemma exists_mem_defectInterval {M δ : ℝ} {c : ℕ} {t : ℝ} (hM : 0 < M)
    (ht : defectDist M t ∉ Set.Ioo ((c : ℝ) * δ) (((c : ℝ) + 1) * δ)) :
    ∃ q : ℤ × Bool, t ∈ defectInterval M δ c q := by
  have hfl : M * (⌊t / M⌋ : ℝ) ≤ t := by
    rw [mul_comm]; exact (le_div_iff₀ hM).mp (Int.floor_le (t / M))
  have hlt : t < M * ((⌊t / M⌋ : ℝ) + 1) := by
    rw [mul_comm]; exact (div_lt_iff₀ hM).mp (Int.lt_floor_add_one (t / M))
  simp only [defectDist, mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with hle | hge
  · rcases min_le_iff.mp hle with h1 | h2
    · exact ⟨(⌊t / M⌋, true), by
        simp only [defectInterval, ↓reduceIte, mem_Icc]; constructor <;> linarith⟩
    · exact ⟨(⌊t / M⌋ + 1, true), by
        simp only [defectInterval, ↓reduceIte, mem_Icc, Int.cast_add, Int.cast_one]
        constructor <;> linarith⟩
  · rcases le_min_iff.mp hge with ⟨h1, h2⟩
    exact ⟨(⌊t / M⌋, false), by
      simp only [defectInterval, Bool.false_eq_true, ↓reduceIte, mem_Icc]; constructor <;> linarith⟩

private lemma exists_color_avoiding_defect {m n p : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : Fin m → ℤ) (hx : {j : Fin m | ¬ ((2 ^ p : ℤ) ∣ x j)}.ncard ≤ n) :
    ∃ c : Fin (n + 1), ∀ j : Fin m,
      defectDist ((2 : ℝ) ^ p) (x j : ℝ) ∉
        Set.Ioo ((c.val : ℝ) * δ) (((c.val : ℝ) + 1) * δ) := by
  by_contra h; push Not at h; choose f hf using h
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq; have h1 := hf c₁; have h2 := hf c₂; rw [heq] at h1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : ((c₁.val : ℝ) + 1) * δ ≤ (c₂.val : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hδ.le
      linarith [h1.2, h2.1]
    · have : ((c₂.val : ℝ) + 1) * δ ≤ (c₁.val : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hδ.le
      linarith [h2.2, h1.1]
  let B : Set (Fin m) := {j : Fin m | ¬ ((2 ^ p : ℤ) ∣ x j)}
  have hsub : Set.range f ⊆ B := by
    rintro _ ⟨c, rfl⟩ hdvd
    have hz := defectDist_eq_zero_of_dvd (by simpa using hdvd : ((2 ^ p : ℕ) : ℤ) ∣ x (f c))
    have hmem := hf c; rw [hz] at hmem
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c.val) hδ.le, hmem.1]
  have hcard : n + 1 ≤ B.ncard := by
    have h1 : (Set.range f).ncard = n + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    exact h1 ▸ Set.ncard_le_ncard hsub (Set.toFinite B)
  dsimp only [B] at hcard; omega

/-- **Zhu--Wu bounded-defect integer coloring lemma** (`[omega+k]` Lemma 3.8):
for `m, n, p : ℕ` and `R > 0` satisfying $4 (n + 1) (R + 1) \le 2^p$, the subspace
`Z := {x : Fin m → ℤ | {j : Fin m | ¬ ((2 ^ p : ℤ) ∣ x j)}.ncard ≤ n}` (with the `ℓ^∞` metric)
admits an `(n + 1)`-metric coloring at separation scale `R` with uniform diameter bound `2 ^ p`. -/
theorem exists_bounded_defect_int_coloring (m n p : ℕ) {R : ℝ} (hR : 0 < R)
    (hbound : 4 * (n + 1 : ℝ) * (R + 1) ≤ (2 : ℝ) ^ p) :
    ∃ 𝒰 : Fin (n + 1) → Set (Set ↥{x : Fin m → ℤ |
        {j : Fin m | ¬ ((2 ^ p : ℤ) ∣ x j)}.ncard ≤ n}),
      HasMetricColoring R ((2 : ℝ) ^ p) n 𝒰 := by
  classical
  let Z : Set (Fin m → ℤ) := {x : Fin m → ℤ | {j : Fin m | ¬ ((2 ^ p : ℤ) ∣ x j)}.ncard ≤ n}
  let M : ℝ := (2 : ℝ) ^ p; let δ : ℝ := 2 * (R + 1)
  have hM : 0 < M := by positivity
  have hδ : 0 < δ := by positivity
  have hbound' : 2 * (n + 1 : ℝ) * δ ≤ M := by dsimp only [δ, M]; linarith
  let Q : Fin (n + 1) → (Fin m → ℤ × Bool) → Set ↥Z := fun c a ↦
    {x : ↥Z | ∀ j : Fin m, (x.val j : ℝ) ∈ defectInterval M δ c.val (a j)}
  refine ⟨fun c ↦ Set.range (Q c), ?_, ?_, ?_⟩
  · intro c; refine isBoundedCover_range.mpr fun a x hx y hy ↦ ?_
    rw [Subtype.dist_eq]; refine (dist_pi_le_iff hM.le).mpr fun j ↦ ?_
    rw [Int.dist_eq]; exact abs_sub_le_of_mem_defectInterval hδ hbound' (hx j) (hy j)
  · intro c; refine isScaleDisjointFamily_range_of_indexed fun a₁ a₂ hne x hx y hy ↦ ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hsep := defect_sep_of_ne hδ hbound' hj (hx j) (hy j)
    have hRlt : R < δ := by dsimp only [δ]; linarith
    rw [Subtype.dist_eq]
    calc R < δ := hRlt
      _ ≤ |(x.val j : ℝ) - (y.val j : ℝ)| := hsep
      _ = dist (x.val j) (y.val j) := (Int.dist_eq _ _).symm
      _ ≤ dist x.val y.val := dist_le_pi_dist x.val y.val j
  · intro x; obtain ⟨c, hc⟩ := exists_color_avoiding_defect hδ x.val x.property
    choose a ha using fun j ↦ exists_mem_defectInterval hM (hc j)
    exact ⟨Q c a, mem_iUnion.mpr ⟨c, a, rfl⟩, ha⟩

/-- Power-scale corollary of `Metric.exists_bounded_defect_int_coloring`: for every `n, r : ℕ`,
there exists `p ≥ 2 ^ r` such that for all `m : ℕ`, the bounded-defect sublattice of `Fin m → ℤ`
admits an `(n + 1)`-metric coloring at scale `2 ^ r` and diameter `2 ^ p`. -/
theorem exists_pow_bounded_defect_int_coloring (n r : ℕ) :
    ∃ p : ℕ, 2 ^ r ≤ p ∧ ∀ m : ℕ, ∃ 𝒰 : Fin (n + 1) → Set (Set ↥{x : Fin m → ℤ |
        {j : Fin m | ¬ ((2 ^ p : ℤ) ∣ x j)}.ncard ≤ n}),
      HasMetricColoring (2 ^ r : ℝ) ((2 : ℝ) ^ p) n 𝒰 := by
  let p : ℕ := max (2 ^ r) (4 * (n + 1) * (2 ^ r + 1))
  refine ⟨p, le_max_left _ _, fun m ↦ ?_⟩
  have h1 : 4 * (n + 1) * (2 ^ r + 1) ≤ p := le_max_right _ _
  have hbound : 4 * (n + 1 : ℝ) * ((2 ^ r : ℝ) + 1) ≤ (2 : ℝ) ^ p := by
    exact_mod_cast h1.trans (Nat.lt_two_pow_self (n := p)).le
  exact exists_bounded_defect_int_coloring m n p (by positivity) hbound

end SeparatedUnionAndBoundedDefect

section Witnesses

theorem trasdim_of_isEmpty (X : Type*) [PseudoMetricSpace X] [IsEmpty X] : trasdim X = 0 := by
  rw [trasdim_def, Set.univ_eq_empty_iff.mpr ‹IsEmpty X›, trasdimSet_empty]

theorem coasdim_of_isEmpty (X : Type*) [PseudoMetricSpace X] [IsEmpty X] : coasdim X = ⊥ := by
  rw [coasdim_def, Set.univ_eq_empty_iff.mpr ‹IsEmpty X›, coasdimSet_empty]

theorem hasCoasdimLE_zero_of_boundedSpace (X : Type*) [PseudoMetricSpace X] [BoundedSpace X] :
    HasCoasdimLE 0 X :=
  hasCoasdimLE_natCast_iff_hasAsymptoticDimLE.mpr
    ((@CoarseSpace.asymptoticDim_eq_zero_iff X (CoarseSpace.ofPseudoMetricSpace X)).mp
      CoarseSpace.asymptoticDim_ofPseudoMetricSpace_of_boundedSpace)

theorem trasdim_of_boundedSpace (X : Type*) [PseudoMetricSpace X] [BoundedSpace X] :
    trasdim X = 0 :=
  nonpos_iff_eq_zero.mp (hasCoasdimLE_zero_of_boundedSpace X).trasdim_le

theorem coasdim_of_boundedSpace (X : Type*) [PseudoMetricSpace X] [Nonempty X] [BoundedSpace X] :
    coasdim X = ((0 : Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) := by
  refine le_antisymm (coasdim_le_coe_iff.mpr (hasCoasdimLE_zero_of_boundedSpace X)) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨β, hβ, _⟩ := coasdim_lt_coe_iff.mp hlt; exact (not_lt_bot hβ).elim

/-- Whenever `@CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) = d` on a nonempty
pseudometric space `X`, `coasdim X = ((d : Ordinal.{0}) : WithBot (WithTop Ordinal.{0}))`. -/
theorem coasdim_eq_natCast_of_asymptoticDim_eq {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {d : ℕ} (h : @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) = d) :
    coasdim X = ((d : Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) := by
  have hle : HasCoasdimLE (d : Ordinal.{0}) X :=
    hasCoasdimLE_natCast_iff_hasAsymptoticDimLE.mpr
      ((@CoarseSpace.asymptoticDim_le_natCast_iff X (CoarseSpace.ofPseudoMetricSpace X) d).mp h.le)
  refine le_antisymm (coasdim_le_coe_iff.mpr hle) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨β, hβ, hβX⟩ := coasdim_lt_coe_iff.mp hlt
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.natCast_lt_omega0 d))
  have hle_k : @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) ≤ k :=
    (@CoarseSpace.asymptoticDim_le_natCast_iff X (CoarseSpace.ofPseudoMetricSpace X) k).mpr
      (hasCoasdimLE_natCast_iff_hasAsymptoticDimLE.mp hβX)
  rw [h] at hle_k
  exact Nat.not_le_of_gt (Nat.cast_lt.mp hβ) (WithTop.coe_le_coe.mp hle_k)

theorem coasdim_real : coasdim ℝ = ((1 : Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) := by
  have h1 : @CoarseSpace.asymptoticDim ℝ (CoarseSpace.ofPseudoMetricSpace ℝ) = (1 : ℕ) :=
    CoarseSpace.asymptoticDim_ofPseudoMetricSpace_real
  simpa using coasdim_eq_natCast_of_asymptoticDim_eq h1

theorem coasdim_int : coasdim ℤ = ((1 : Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) := by
  have h1 : @CoarseSpace.asymptoticDim ℤ (CoarseSpace.ofPseudoMetricSpace ℤ) = (1 : ℕ) :=
    CoarseSpace.asymptoticDim_ofPseudoMetricSpace_int
  simpa using coasdim_eq_natCast_of_asymptoticDim_eq h1

theorem coasdim_pi_int (d : ℕ) :
    coasdim (Fin d → ℤ) = ((d : Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) :=
  coasdim_eq_natCast_of_asymptoticDim_eq (asymptoticDim_pi_int d)

theorem coasdim_pi_real (d : ℕ) :
    coasdim (Fin d → ℝ) = ((d : Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) :=
  coasdim_eq_natCast_of_asymptoticDim_eq (asymptoticDim_pi_real d)

theorem coasdim_euclideanSpace (d : ℕ) :
    coasdim (EuclideanSpace ℝ (Fin d)) = ((d : Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) :=
  coasdim_eq_natCast_of_asymptoticDim_eq (asymptoticDim_euclideanSpace d)

theorem not_hasCoasdimLE_zero_real : ¬ HasCoasdimLE 0 ℝ := fun h ↦
  Bornology.not_boundedSpace_real
    (CoarseSpace.asymptoticDim_ofPseudoMetricSpace_eq_zero_iff_boundedSpace_of_isLengthSpace.mp
      ((@CoarseSpace.asymptoticDim_eq_zero_iff ℝ (CoarseSpace.ofPseudoMetricSpace ℝ)).mpr
        (hasCoasdimLE_natCast_iff_hasAsymptoticDimLE.mp (by simpa using h))))

private lemma one_le_trasdim_of_nat_chain {X : Type*} [PseudoMetricSpace X] (f : ℕ → X)
    (hstep : ∀ m : ℕ, dist (f m) (f (m + 1)) ≤ 1)
    (hunbdd : ∀ D : ℝ, ∃ m : ℕ, D < dist (f 0) (f m)) :
    (1 : WithTop Ordinal.{0}) ≤ trasdim X := by
  have hmem : ({1} : Finset ℕ) ∈ trasdimFamily X := by
    rw [trasdimFamily_def, mem_trasdimFamilySet_iff_no_ambient]
    refine ⟨Finset.singleton_nonempty 1, fun ⟨D, _, 𝒰, hBdd, hDisj, hCov⟩ ↦ ?_⟩
    let i₀ : ({1} : Finset ℕ) := ⟨1, Finset.mem_singleton_self 1⟩
    have hi₀ : (i₀.val : ℝ) = 1 := by simp [i₀]
    have hcov_one : ∀ x : X, ∃ U ∈ 𝒰 i₀, x ∈ U := fun x ↦ by
      obtain ⟨i, U, hU, hxU⟩ := mem_iUnion.mp (hCov (mem_univ x))
      exact ⟨U, (Subtype.ext (Finset.mem_singleton.mp i.property) : i = i₀) ▸ hU, hxU⟩
    obtain ⟨U₀, hU₀, h0U₀⟩ := hcov_one (f 0)
    have hmem_nat : ∀ m : ℕ, f m ∈ U₀ := fun m ↦ by
      induction m with
      | zero => exact h0U₀
      | succ m ih =>
        obtain ⟨U₁, hU₁, hmU₁⟩ := hcov_one (f (m + 1))
        exact ((hDisj i₀).eq_of_dist_le hU₀ hU₁ ih hmU₁ ((hstep m).trans_eq hi₀.symm)) ▸ hmU₁
    obtain ⟨m, hm⟩ := hunbdd D
    exact hm.not_ge (hBdd i₀ U₀ hU₀ (f 0) h0U₀ (f m) (hmem_nat m))
  have hcard := Borst.card_le_ord hmem
  rw [Finset.card_singleton, Nat.cast_one] at hcard; exact hcard

theorem trasdim_real : trasdim ℝ = 1 := by
  have hle : trasdim ℝ ≤ 1 := by
    have h1 : HasCoasdimLE 1 ℝ := by simpa using coasdim_le_coe_iff.mp coasdim_real.le
    simpa using h1.trasdim_le
  refine le_antisymm hle (one_le_trasdim_of_nat_chain (fun m : ℕ ↦ (m : ℝ))
    (fun m ↦ by rw [Real.dist_eq]; push_cast; norm_num) fun D ↦ ?_)
  obtain ⟨m, hm⟩ := exists_nat_gt D
  exact ⟨m, by simpa [Real.dist_eq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using hm⟩

theorem trasdim_int : trasdim ℤ = 1 := by
  have hle : trasdim ℤ ≤ 1 := by
    have h1 : HasCoasdimLE 1 ℤ := by simpa using coasdim_le_coe_iff.mp coasdim_int.le
    simpa using h1.trasdim_le
  refine le_antisymm hle (one_le_trasdim_of_nat_chain (fun m : ℕ ↦ (m : ℤ))
    (fun m ↦ by rw [Int.dist_eq]; push_cast; norm_num) fun D ↦ ?_)
  obtain ⟨m, hm⟩ := exists_nat_gt D
  exact ⟨m, by simpa [Int.dist_eq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using hm⟩

end Witnesses
end Metric
