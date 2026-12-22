module

public import PaperLib.Combinatorics.Additive.Bohr
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Proper Centered Progressions in Bohr Sets

This module applies Minkowski's second theorem on successive minima to construct `k`-proper
(and `1`-proper) centered generalized arithmetic progressions inside chordal Bohr sets on cyclic
groups `ZMod N`, together with concrete base-case and small-radius sharpness witnesses.

## Main declarations

- `AddChar.exists_kProper_centeredProgression_subset_bohrFinset`: for any `N ≥ 1`, finite character
  set `Γ : Finset (AddChar (ZMod N) ℂ)`, `ρ > 0`, and `k ≥ 1`, there exists a `k`-proper centered
  progression `P` of formal dimension `#Γ + 1` with `(P.dilate k).toFinset ⊆ bohrFinset Γ ρ`,
  `#P.toFinset = P.volume`, and `#P.toFinset ≥ N * δ * η ^ #Γ` where
  `δ = 1 / (3 * k * (#Γ + 1))` and `η = min δ (ρ / (2 * π * k * (#Γ + 1)))`.
- `AddChar.exists_centeredProgression_subset_bohrFinset`: the `k = 1` proper progression corollary.
- `AddChar.bohrFinset_empty_eq_univ`, `AddChar.exists_proper_centeredProgression_bohrFinset_empty`,
  `AddChar.bohrFinset_singleton_zmod_four_eq_zero`, `AddChar.bohrFinset_singleton_one_eq_zero`,
  `AddChar.not_exists_uniform_bohrFinset_card_lower_bound`: base-case and radius-sharpness
  witnesses showing why the cardinality factor depends on `ρ`.

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Module Submodule
open scoped BigOperators Pointwise

namespace AddChar

/-! ### Auxiliary Lattice, Character, and Gauge Helpers -/

private lemma zmodAddEquiv_apply_intCast {N : ℕ} [NeZero N]
    (ψ : AddChar (ZMod N) ℂ) (z : ℤ) :
    ψ (z : ZMod N) =
      Complex.exp
        ((2 * Real.pi *
          ((((((zmodAddEquiv (n := N)).symm ψ).val : ℤ) : ℝ) * (z : ℝ)) / (N : ℝ))) *
          Complex.I) := by
  set a : ZMod N := (zmodAddEquiv (n := N)).symm ψ
  have ha : ψ = zmodAddEquiv (n := N) ((a.val : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, AddEquiv.apply_symm_apply]
  rw [ha, zmodAddEquiv_apply]
  change (zmod N ((a.val : ℤ) : ZMod N) ((z : ℤ) : ZMod N) : ℂ) = _
  rw [zmod_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

private lemma bohrLatticeEquiv_apply_add {N r : ℕ} (ξ : Fin r → ℝ) (x y : Fin (r + 1) → ℝ) :
    (Fin.cases ((x 0 + y 0) / (N : ℝ))
      (fun j ↦ ((x 0 + y 0) * ξ j) / (N : ℝ) + (x j.succ + y j.succ)) : Fin (r + 1) → ℝ) =
      Fin.cases (x 0 / (N : ℝ)) (fun j ↦ (x 0 * ξ j) / (N : ℝ) + x j.succ) +
        Fin.cases (y 0 / (N : ℝ)) (fun j ↦ (y 0 * ξ j) / (N : ℝ) + y j.succ) := by
  ext t
  induction t using Fin.cases with
  | zero => simp [add_div]
  | succ j => simp only [Fin.cases_succ, Pi.add_apply]; ring

private lemma bohrLatticeEquiv_apply_smul {N r : ℕ} (ξ : Fin r → ℝ) (c : ℝ)
    (x : Fin (r + 1) → ℝ) :
    (Fin.cases ((c * x 0) / (N : ℝ))
      (fun j ↦ (c * x 0 * ξ j) / (N : ℝ) + c * x j.succ) : Fin (r + 1) → ℝ) =
      c • Fin.cases (x 0 / (N : ℝ)) (fun j ↦ (x 0 * ξ j) / (N : ℝ) + x j.succ) := by
  ext t
  induction t using Fin.cases with
  | zero => simp [mul_div_assoc]
  | succ j => simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul]; ring

private noncomputable def bohrLatticeEquiv {N r : ℕ} (hN : (N : ℝ) ≠ 0) (ξ : Fin r → ℝ) :
    (Fin (r + 1) → ℝ) ≃ₗ[ℝ] (Fin (r + 1) → ℝ) where
  toFun x := Fin.cases (x 0 / (N : ℝ)) (fun j ↦ (x 0 * ξ j) / (N : ℝ) + x j.succ)
  invFun y := Fin.cases ((N : ℝ) * y 0) (fun j ↦ y j.succ - ξ j * y 0)
  map_add' x y := bohrLatticeEquiv_apply_add ξ x y
  map_smul' c x := bohrLatticeEquiv_apply_smul ξ c x
  left_inv x := by
    ext t
    induction t using Fin.cases with
    | zero => simp only [Fin.cases_zero]; field_simp
    | succ j => simp only [Fin.cases_succ, Fin.cases_zero]; field_simp; ring
  right_inv y := by
    ext t
    induction t using Fin.cases with
    | zero => simp only [Fin.cases_zero]; field_simp
    | succ j => simp only [Fin.cases_succ, Fin.cases_zero]; field_simp; ring

private noncomputable def bohrBasis {N r : ℕ} (hN : (N : ℝ) ≠ 0) (ξ : Fin r → ℝ) :
    Basis (Fin (r + 1)) ℝ (Fin (r + 1) → ℝ) :=
  (Pi.basisFun ℝ (Fin (r + 1))).map (bohrLatticeEquiv hN ξ)

private lemma bohrBasis_zero_zero {N r : ℕ} (hN : (N : ℝ) ≠ 0) (ξ : Fin r → ℝ) :
    bohrBasis hN ξ 0 0 = 1 / (N : ℝ) := by
  simp [bohrBasis, bohrLatticeEquiv, Pi.basisFun_apply]

private lemma bohrBasis_zero_succ {N r : ℕ} (hN : (N : ℝ) ≠ 0) (ξ : Fin r → ℝ) (j : Fin r) :
    bohrBasis hN ξ 0 j.succ = ξ j / (N : ℝ) := by
  simp [bohrBasis, bohrLatticeEquiv, Pi.basisFun_apply]

private lemma bohrBasis_succ {N r : ℕ} (hN : (N : ℝ) ≠ 0) (ξ : Fin r → ℝ) (k : Fin r) :
    bohrBasis hN ξ k.succ = (Pi.single k.succ (1 : ℝ) : Fin (r + 1) → ℝ) := by
  ext t
  rw [bohrBasis, Basis.map_apply, Pi.basisFun_apply]
  change (bohrLatticeEquiv hN ξ (Pi.single k.succ (1 : ℝ))) t = _
  have h0 : (Pi.single k.succ (1 : ℝ) : Fin (r + 1) → ℝ) 0 = 0 :=
    Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm _
  induction t using Fin.cases with
  | zero =>
    change (Pi.single k.succ (1 : ℝ) : Fin (r + 1) → ℝ) 0 / (N : ℝ) =
      (Pi.single k.succ (1 : ℝ) : Fin (r + 1) → ℝ) 0
    rw [h0, zero_div]
  | succ j =>
    change (Pi.single k.succ (1 : ℝ) : Fin (r + 1) → ℝ) 0 * ξ j / (N : ℝ) +
        (Pi.single k.succ (1 : ℝ) : Fin (r + 1) → ℝ) j.succ =
      (Pi.single k.succ (1 : ℝ) : Fin (r + 1) → ℝ) j.succ
    rw [h0, zero_mul, zero_div, zero_add]

private lemma covolume_span_bohrBasis {N r : ℕ} (hN : 0 < (N : ℝ)) (ξ : Fin r → ℝ) :
    ZLattice.covolume (span ℤ (Set.range (bohrBasis hN.ne' ξ))) = 1 / (N : ℝ) := by
  let b := bohrBasis hN.ne' ξ
  let L := span ℤ (Set.range b)
  let bZ : Basis (Fin (r + 1)) ℤ L := b.restrictScalars ℤ
  rw [ZLattice.covolume_eq_det L bZ]
  have hmat : Matrix.of ((↑) ∘ bZ) = Matrix.of b := by
    ext i j
    change ((bZ i : Fin (r + 1) → ℝ) j) = b i j
    rw [b.restrictScalars_apply ℤ i]
  rw [hmat]
  have htri : (Matrix.of b).IsUpperTriangular := by
    intro i j hij
    change b i j = 0
    induction i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero j)
    | succ k =>
      dsimp only [b]
      rw [bohrBasis_succ hN.ne' ξ k]
      exact Pi.single_eq_of_ne hij.ne _
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_succ]
  have hdiag : ∀ k : Fin r, Matrix.of b k.succ k.succ = 1 := fun k ↦ by
    change bohrBasis hN.ne' ξ k.succ k.succ = 1
    rw [bohrBasis_succ hN.ne' ξ k]
    simp
  have hb00 : Matrix.of b 0 0 = 1 / (N : ℝ) := bohrBasis_zero_zero hN.ne' ξ
  simp only [hdiag, hb00, Finset.prod_const_one, mul_one]
  exact abs_of_pos (one_div_pos.mpr hN)

private noncomputable def bohrBody {r : ℕ} (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ConvexBody (Fin (r + 1) → ℝ) where
  carrier := Set.Icc (-Fin.cases δ (fun _ ↦ η)) (Fin.cases δ (fun _ ↦ η))
  convex' := convex_Icc _ _
  isCompact' := by
    rw [← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  nonempty' := ⟨0, fun i ↦ by
    induction i using Fin.cases with
    | zero => simp [hδ.le]
    | succ j => simp [hη.le],
    fun i ↦ by
    induction i using Fin.cases with
    | zero => simp [hδ.le]
    | succ j => simp [hη.le]⟩

private lemma zero_mem_interior_bohrBody {r : ℕ} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (0 : Fin (r + 1) → ℝ) ∈
      interior (bohrBody (r := r) δ η hδ hη : Set (Fin (r + 1) → ℝ)) := by
  let bound : Fin (r + 1) → ℝ := Fin.cases δ (fun _ ↦ η)
  have hbound : ∀ i, 0 < bound i := fun i ↦ by
    induction i using Fin.cases with
    | zero => exact hδ
    | succ j => exact hη
  let U : Set (Fin (r + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (-bound i) (bound i)
  refine mem_interior.mpr ⟨U, fun x hx ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩,
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo,
    fun i _ ↦ ⟨neg_lt_zero.mpr (hbound i), hbound i⟩⟩
  · exact (hx i (Set.mem_univ i)).1.le
  · exact (hx i (Set.mem_univ i)).2.le

private lemma symm_bohrBody {r : ℕ} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ x ∈ bohrBody (r := r) δ η hδ hη, -x ∈ bohrBody (r := r) δ η hδ hη := by
  intro x hx
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · exact neg_le_neg (hx.2 i)
  · exact neg_le.mp (hx.1 i)

private lemma volume_real_bohrBody {r : ℕ} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    volume.real (bohrBody (r := r) δ η hδ hη : Set (Fin (r + 1) → ℝ)) =
      2 ^ (r + 1) * δ * η ^ r := by
  let bound : Fin (r + 1) → ℝ := Fin.cases δ (fun _ ↦ η)
  have hle : -bound ≤ bound := fun i ↦ by
    induction i using Fin.cases with
    | zero => exact neg_le_self hδ.le
    | succ j => exact neg_le_self hη.le
  rw [measureReal_def]
  change (volume (Set.Icc (-bound) bound)).toReal = _
  rw [Real.volume_Icc_pi_toReal hle, Fin.prod_univ_succ]
  simp only [bound, Pi.neg_apply, Fin.cases_zero, Fin.cases_succ, sub_neg_eq_add,
    ← two_mul, Finset.prod_const, Finset.card_fin]
  ring

private lemma gauge_smul_real_of_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hsym : ∀ x ∈ s, -x ∈ s) (a : ℝ) (x : E) :
    gauge s (a • x) = |a| * gauge s x := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, gauge_smul_of_nonneg ha x, smul_eq_mul]
  · rw [abs_of_nonpos ha, show a • x = -((-a) • x) by rw [neg_smul, neg_neg],
      gauge_neg hsym, gauge_smul_of_nonneg (neg_nonneg.mpr ha) x, smul_eq_mul]

private lemma gauge_sum_zsmul_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E)) (hsym : ∀ x ∈ K, -x ∈ K)
    (t : Finset ι) (c : ι → ℤ) (w : ι → E) :
    gauge (K : Set E) (∑ i ∈ t, c i • w i) ≤
      ∑ i ∈ t, |(c i : ℝ)| * gauge (K : Set E) (w i) := by
  have habs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK)
  refine (gauge_sum_le K.convex habs t fun i ↦ c i • w i).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← Int.cast_smul_eq_zsmul ℝ, gauge_smul_real_of_symm hsym]

/-! ### Proper Centered Progressions inside Bohr Sets -/

/-- **Lattice-Minkowski proper centered GAP in a Bohr set (`k`-proper form)**: for any `N ≥ 1`,
finite character set `Γ : Finset (AddChar (ZMod N) ℂ)`, radius `ρ > 0`, and dilation factor `k ≥ 1`,
there exists a `k`-proper centered progression `P` of formal dimension `#Γ + 1` whose `k`-dilate
lies inside `bohrFinset Γ ρ`, with `#P.toFinset = P.volume` and cardinality bounded below by
`N * (1 / (3 * k * (#Γ + 1))) *`
`(min (1 / (3 * k * (#Γ + 1))) (ρ / (2 * π * k * (#Γ + 1)))) ^ #Γ`. -/
theorem exists_kProper_centeredProgression_subset_bohrFinset
    {N : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ))
    {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : AddCommGroup.CenteredProgression (ZMod N),
      P.dim = #Γ + 1 ∧
      P.IsKProper k ∧
      (P.dilate k).toFinset ⊆ bohrFinset Γ ρ ∧
      #P.toFinset = P.volume ∧
      (N : ℝ) * (1 / (3 * (k : ℝ) * ((#Γ : ℝ) + 1))) *
        (min (1 / (3 * (k : ℝ) * ((#Γ : ℝ) + 1)))
          (ρ / (2 * Real.pi * (k : ℝ) * ((#Γ : ℝ) + 1)))) ^ #Γ ≤
        (#P.toFinset : ℝ) := by
  classical
  set r : ℕ := #Γ
  let eΓ : Fin r ≃ Γ := (Fintype.equivFinOfCardEq (Fintype.card_coe Γ)).symm
  let ξInt : Fin r → ℤ := fun j ↦ ((zmodAddEquiv (n := N)).symm (eΓ j).val).val
  let ξ : Fin r → ℝ := fun j ↦ (ξInt j : ℝ)
  have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  let b := bohrBasis hNpos.ne' ξ
  let L : Submodule ℤ (Fin (r + 1) → ℝ) := span ℤ (Set.range b)
  let δ : ℝ := 1 / (3 * (k : ℝ) * ((r : ℝ) + 1))
  let η : ℝ := min δ (ρ / (2 * Real.pi * (k : ℝ) * ((r : ℝ) + 1)))
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := lt_min hδ (by positivity)
  let K : ConvexBody (Fin (r + 1) → ℝ) := bohrBody δ η hδ hη
  have hK₀ : (0 : Fin (r + 1) → ℝ) ∈ interior (K : Set (Fin (r + 1) → ℝ)) :=
    zero_mem_interior_bohrBody hδ hη
  have hKs : ∀ x ∈ K, -x ∈ K := symm_bohrBody hδ hη
  have hdim : finrank ℝ (Fin (r + 1) → ℝ) = r + 1 := Module.finrank_fin_fun ℝ
  let edim : Fin (r + 1) ≃ Fin (finrank ℝ (Fin (r + 1) → ℝ)) := finCongr hdim.symm
  obtain ⟨w0, hw0_ind, hw0_spec⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin L hK₀
  let w : Fin (r + 1) → (Fin (r + 1) → ℝ) := w0 ∘ edim
  let lam : Fin (r + 1) → ℝ := fun i ↦ ZLattice.successiveMin L K (edim i)
  have hw_ind : LinearIndependent ℝ w := hw0_ind.comp edim edim.injective
  have hwL : ∀ i, w i ∈ L := fun i ↦ (hw0_spec (edim i)).1
  have hwg : ∀ i, gauge (K : Set (Fin (r + 1) → ℝ)) (w i) = lam i :=
    fun i ↦ (hw0_spec (edim i)).2
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ ZLattice.successiveMin_pos L hK₀ (edim i)
  let bZ : Basis (Fin (r + 1)) ℤ L := b.restrictScalars ℤ
  let c : Fin (r + 1) → Fin (r + 1) → ℤ := fun i m ↦ bZ.repr ⟨w i, hwL i⟩ m
  have hw_rep : ∀ i, w i = ∑ m, c i m • b m := fun i ↦ by
    have hsum := congr_arg Subtype.val (bZ.sum_repr ⟨w i, hwL i⟩)
    rw [Submodule.coe_sum] at hsum
    change (∑ m, ((c i m • bZ m : L) : Fin (r + 1) → ℝ)) = w i at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coe_smul_of_tower, b.restrictScalars_apply ℤ m]
  let P : AddCommGroup.CenteredProgression (ZMod N) :=
    ⟨r + 1, fun i ↦ (c i 0 : ZMod N), fun i ↦ ⌊1 / lam i⌋₊⟩
  have hP_eval : ∀ ℓ : Fin (r + 1) → ℤ,
      P.eval ℓ = ((∑ i, ℓ i * c i 0 : ℤ) : ZMod N) := fun ℓ ↦ by
    rw [AddCommGroup.CenteredProgression.eval_def]
    simp [P]
  have hu_coord : ∀ ℓ : Fin (r + 1) → ℤ,
      let z : Fin (r + 1) → ℤ := fun m ↦ ∑ i, ℓ i * c i m
      (∑ i, ℓ i • w i) 0 = (z 0 : ℝ) / (N : ℝ) ∧
        ∀ j : Fin r, (∑ i, ℓ i • w i) j.succ =
          (z 0 : ℝ) * ξ j / (N : ℝ) + (z j.succ : ℝ) := by
    intro ℓ z
    have hu_eq : ∑ i, ℓ i • w i = ∑ m, z m • b m := by
      calc
        ∑ i, ℓ i • w i = ∑ i, ℓ i • ∑ m, c i m • b m := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hw_rep i]
        _ = ∑ i, ∑ m, (ℓ i * c i m) • b m := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [smul_smul]
        _ = ∑ m, ∑ i, (ℓ i * c i m) • b m := Finset.sum_comm
        _ = ∑ m, z m • b m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_smul]
    rw [hu_eq]
    constructor
    · simp only [Finset.sum_apply, zsmul_eq_mul, Fin.sum_univ_succ]
      have hb0 : b 0 0 = 1 / (N : ℝ) := bohrBasis_zero_zero hNpos.ne' ξ
      have hbs : ∀ m : Fin r, b m.succ 0 = 0 := fun m ↦ by
        change bohrBasis hNpos.ne' ξ m.succ 0 = 0
        rw [bohrBasis_succ hNpos.ne' ξ m]
        simp
      simp [hb0, hbs, div_eq_mul_inv]
    · intro j
      simp only [Finset.sum_apply, zsmul_eq_mul, Fin.sum_univ_succ]
      have hb0 : b 0 j.succ = ξ j / (N : ℝ) := bohrBasis_zero_succ hNpos.ne' ξ j
      have hbs : ∀ m : Fin r, b m.succ j.succ = if m = j then 1 else 0 := fun m ↦ by
        change bohrBasis hNpos.ne' ξ m.succ j.succ = _
        rw [bohrBasis_succ hNpos.ne' ξ m, Pi.single_apply]
        simp [eq_comm]
      simp [hb0, hbs, mul_div_assoc]
  have hgauge_bound : ∀ {M : ℝ} (_hM : 0 ≤ M) (ℓ : Fin (r + 1) → ℤ),
      (∀ i, |(ℓ i : ℝ)| ≤ M * ⌊1 / lam i⌋₊) →
      gauge (K : Set (Fin (r + 1) → ℝ)) (∑ i, ℓ i • w i) ≤ M * ((r : ℝ) + 1) := by
    intro M hM ℓ hℓ
    calc
      gauge (K : Set (Fin (r + 1) → ℝ)) (∑ i, ℓ i • w i)
        ≤ ∑ i, |(ℓ i : ℝ)| * gauge (K : Set (Fin (r + 1) → ℝ)) (w i) :=
          gauge_sum_zsmul_le hK₀ hKs Finset.univ ℓ w
      _ = ∑ i, |(ℓ i : ℝ)| * lam i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hwg i]
      _ ≤ ∑ i, (M * ⌊1 / lam i⌋₊) * lam i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hℓ i) (hlam_pos i).le
      _ ≤ ∑ _i : Fin (r + 1), M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hfl : (⌊1 / lam i⌋₊ : ℝ) ≤ 1 / lam i :=
            Nat.floor_le (div_nonneg zero_le_one (hlam_pos i).le)
          have hle1 : (⌊1 / lam i⌋₊ : ℝ) * lam i ≤ 1 := by
            calc
              (⌊1 / lam i⌋₊ : ℝ) * lam i ≤ (1 / lam i) * lam i :=
                mul_le_mul_of_nonneg_right hfl (hlam_pos i).le
              _ = 1 := one_div_mul_cancel (hlam_pos i).ne'
          calc
            (M * ⌊1 / lam i⌋₊) * lam i = M * ((⌊1 / lam i⌋₊ : ℝ) * lam i) := by ring
            _ ≤ M * 1 := mul_le_mul_of_nonneg_left hle1 hM
            _ = M := mul_one M
      _ = M * ((r : ℝ) + 1) := by simp [mul_comm]
  have hK_coords : ∀ {t : ℝ} (ht : 0 < t) {u : Fin (r + 1) → ℝ},
      gauge (K : Set (Fin (r + 1) → ℝ)) u ≤ t →
      |u 0| ≤ t * δ ∧ ∀ j : Fin r, |u j.succ| ≤ t * η := by
    intro t ht u hu
    have hmem : u ∈ t • (K : Set (Fin (r + 1) → ℝ)) :=
      (ConvexBody.gauge_le_iff_mem_smul hK₀ ht).mp hu
    obtain ⟨v, hvK, rfl⟩ := Set.mem_smul_set.mp hmem
    have hv0 : |v 0| ≤ δ := abs_le.mpr ⟨by simpa [K, bohrBody] using hvK.1 0,
      by simpa [K, bohrBody] using hvK.2 0⟩
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hv0 ht.le
    · have hvj : |v j.succ| ≤ η := abs_le.mpr ⟨by simpa [K, bohrBody] using hvK.1 j.succ,
        by simpa [K, bohrBody] using hvK.2 j.succ⟩
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hvj ht.le
  have hKProper : P.IsKProper k := by
    rw [AddCommGroup.CenteredProgression.isKProper_def,
      AddCommGroup.CenteredProgression.isProper_def]
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heval
    have hm₁ := AddCommGroup.CenteredProgression.mem_box.mp hℓ₁
    have hm₂ := AddCommGroup.CenteredProgression.mem_box.mp hℓ₂
    let ℓ : Fin (r + 1) → ℤ := ℓ₁ - ℓ₂
    have hℓ_bd : ∀ i, |(ℓ i : ℝ)| ≤ (2 * (k : ℝ)) * ⌊1 / lam i⌋₊ := fun i ↦ by
      have h1 : |ℓ₁ i| ≤ ((k * ⌊1 / lam i⌋₊ : ℕ) : ℤ) := hm₁ i
      have h2 : |ℓ₂ i| ≤ ((k * ⌊1 / lam i⌋₊ : ℕ) : ℤ) := hm₂ i
      have hab : |ℓ i| ≤ 2 * ((k * ⌊1 / lam i⌋₊ : ℕ) : ℤ) := by
        calc
          |ℓ₁ i - ℓ₂ i| ≤ |ℓ₁ i| + |ℓ₂ i| := abs_sub _ _
          _ ≤ ((k * ⌊1 / lam i⌋₊ : ℕ) : ℤ) + ((k * ⌊1 / lam i⌋₊ : ℕ) : ℤ) :=
            add_le_add h1 h2
          _ = 2 * ((k * ⌊1 / lam i⌋₊ : ℕ) : ℤ) := by ring
      have habR : ((|ℓ i| : ℤ) : ℝ) ≤ ((2 * ((k * ⌊1 / lam i⌋₊ : ℕ) : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr hab
      push_cast at habR
      change |(ℓ i : ℝ)| ≤ 2 * ((k : ℝ) * (⌊1 / lam i⌋₊ : ℝ)) at habR
      linarith
    have ht_pos : 0 < (2 * (k : ℝ)) * ((r : ℝ) + 1) :=
      mul_pos (mul_pos two_pos hkpos) hrpos
    have h2k_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := mul_nonneg zero_le_two hkpos.le
    have hu_gauge : gauge (K : Set (Fin (r + 1) → ℝ)) (∑ i, ℓ i • w i) ≤
        (2 * (k : ℝ)) * ((r : ℝ) + 1) :=
      hgauge_bound h2k_nn ℓ hℓ_bd
    obtain ⟨hu0, huj⟩ := hK_coords ht_pos hu_gauge
    have hu0_lt : |(∑ i, ℓ i • w i) 0| < 1 := by
      have hcalc : (2 * (k : ℝ)) * ((r : ℝ) + 1) * δ = 2 / 3 := by
        dsimp only [δ]; field_simp [hkpos.ne', hrpos.ne']
      linarith
    have huj_lt : ∀ j : Fin r, |(∑ i, ℓ i • w i) j.succ| < 1 := fun j ↦ by
      have hle_δ : η ≤ δ := min_le_left _ _
      have hcalc : (2 * (k : ℝ)) * ((r : ℝ) + 1) * η ≤ 2 / 3 := by
        calc
          (2 * (k : ℝ)) * ((r : ℝ) + 1) * η ≤ (2 * (k : ℝ)) * ((r : ℝ) + 1) * δ :=
            mul_le_mul_of_nonneg_left hle_δ ht_pos.le
          _ = 2 / 3 := by dsimp only [δ]; field_simp [hkpos.ne', hrpos.ne']
      linarith [huj j]
    obtain ⟨hu0_eq, huj_eq⟩ := hu_coord ℓ
    set z : Fin (r + 1) → ℤ := fun m ↦ ∑ i, ℓ i * c i m
    have hz0_mod : (z 0 : ZMod N) = 0 := by
      rw [← hP_eval ℓ]
      have hpe : P.eval ℓ = P.eval ℓ₁ - P.eval ℓ₂ := P.eval_sub ℓ₁ ℓ₂
      have heval' : P.eval ℓ₁ = P.eval ℓ₂ := by
        simpa [AddCommGroup.CenteredProgression.dilate_eval] using heval
      rw [hpe, heval', sub_self]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z 0) N).mp hz0_mod
    have hu0_q : (∑ i, ℓ i • w i) 0 = (q : ℝ) := by
      rw [hu0_eq, hq]
      push_cast
      field_simp [hNpos.ne']
    have hq_zero : q = 0 := by
      rw [hu0_q] at hu0_lt
      have hq_int : |q| < 1 := by exact_mod_cast hu0_lt
      exact Int.abs_lt_one_iff.mp hq_int
    have hz0_zero : z 0 = 0 := by rw [hq, hq_zero, mul_zero]
    have hzj_zero : ∀ j : Fin r, z j.succ = 0 := fun j ↦ by
      have huj_z : (∑ i, ℓ i • w i) j.succ = (z j.succ : ℝ) := by
        rw [huj_eq j, hz0_zero]
        simp
      have hlt := huj_lt j
      rw [huj_z] at hlt
      have hj_int : |z j.succ| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.mp hj_int
    have hu_zero : (∑ i, ℓ i • w i) = 0 := by
      ext t
      induction t using Fin.cases with
      | zero => rw [hu0_eq, hz0_zero]; simp
      | succ j => rw [huj_eq j, hz0_zero, hzj_zero j]; simp
    have hu_real : ∑ i, (ℓ i : ℝ) • w i = 0 := by
      rw [← hu_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Int.cast_smul_eq_zsmul ℝ]
    let fℓ : Fin (r + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm fun j ↦ (ℓ j : ℝ)
    have hfℓ_sum : Finsupp.linearCombination ℝ w fℓ = 0 := by
      rw [Finsupp.linearCombination_apply]
      simpa [fℓ, Finsupp.sum_fintype] using hu_real
    have hfℓ_zero : fℓ = 0 := linearIndependent_iff.mp hw_ind fℓ hfℓ_sum
    have hℓ_real : ∀ i, (ℓ i : ℝ) = 0 := fun i ↦ by
      have h := congr_fun (congr_arg DFunLike.coe hfℓ_zero) i
      simpa [fℓ] using h
    ext i
    have hℓi : ℓ i = 0 := Int.cast_eq_zero.mp (hℓ_real i)
    dsimp only [ℓ, Pi.sub_apply] at hℓi
    omega
  have hsub : (P.dilate k).toFinset ⊆ bohrFinset Γ ρ := by
    intro x hx
    rw [mem_bohrFinset_iff]
    obtain ⟨ℓ, hℓ, rfl⟩ := AddCommGroup.CenteredProgression.mem_toFinset.mp hx
    have hℓ_bd : ∀ i, |(ℓ i : ℝ)| ≤ (k : ℝ) * ⌊1 / lam i⌋₊ := fun i ↦ by
      have hi : |ℓ i| ≤ (((P.dilate k).length i : ℕ) : ℤ) := hℓ i
      have hi' : ((|ℓ i| : ℤ) : ℝ) ≤ ((k * ⌊1 / lam i⌋₊ : ℕ) : ℝ) := by exact_mod_cast hi
      push_cast at hi'
      change |(ℓ i : ℝ)| ≤ (k : ℝ) * (⌊1 / lam i⌋₊ : ℝ) at hi'
      exact hi'
    have ht_pos : 0 < (k : ℝ) * ((r : ℝ) + 1) := mul_pos hkpos hrpos
    have hu_gauge : gauge (K : Set (Fin (r + 1) → ℝ)) (∑ i, ℓ i • w i) ≤
        (k : ℝ) * ((r : ℝ) + 1) :=
      hgauge_bound hkpos.le ℓ hℓ_bd
    have huj := (hK_coords ht_pos hu_gauge).2
    obtain ⟨_, huj_eq⟩ := hu_coord ℓ
    set z : Fin (r + 1) → ℤ := fun m ↦ ∑ i, ℓ i * c i m
    intro ψ hψ
    let j : Fin r := eΓ.symm ⟨ψ, hψ⟩
    have hj_eq : (eΓ j).val = ψ := by
      have := congr_arg Subtype.val (eΓ.apply_symm_apply ⟨ψ, hψ⟩)
      exact this
    have hpe : (P.dilate k).eval ℓ = (z 0 : ZMod N) := by
      rw [AddCommGroup.CenteredProgression.dilate_eval]
      exact hP_eval ℓ
    rw [hpe, ← hj_eq, zmodAddEquiv_apply_intCast]
    have hexp_eq :
        Complex.exp
            ((2 * Real.pi * ((ξ j * (z 0 : ℝ)) / (N : ℝ))) * Complex.I) =
          Complex.exp (((2 * Real.pi * (∑ i, ℓ i • w i) j.succ : ℝ) : ℂ) * Complex.I) := by
      have hu_j : (∑ i, ℓ i • w i) j.succ = (z 0 : ℝ) * ξ j / (N : ℝ) + (z j.succ : ℝ) :=
        huj_eq j
      have harg :
          ((2 * Real.pi * (∑ i, ℓ i • w i) j.succ : ℝ) : ℂ) * Complex.I =
            (2 * Real.pi * ((ξ j * (z 0 : ℝ)) / (N : ℝ))) * Complex.I +
              (z j.succ : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast [hu_j]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hξ_def : ((ξInt j : ℤ) : ℝ) = ξ j := rfl
    rw [hξ_def, hexp_eq]
    refine (Complex.norm_exp_ofReal_mul_I_sub_one_le
      (2 * Real.pi * (∑ i, ℓ i • w i) j.succ)).trans ?_
    rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    calc
      2 * Real.pi * |(∑ i, ℓ i • w i) j.succ|
        ≤ 2 * Real.pi * ((k : ℝ) * ((r : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left (huj j) (by positivity)
      _ ≤ 2 * Real.pi *
            ((k : ℝ) * ((r : ℝ) + 1) * (ρ / (2 * Real.pi * (k : ℝ) * ((r : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ht_pos.le) (by positivity)
      _ = ρ := by field_simp [Real.pi_pos.ne', hkpos.ne', hrpos.ne']
  have hProper : P.IsProper := hKProper.isProper hk
  have hcard_eq : #P.toFinset = P.volume := hProper.card_toFinset_eq_volume
  have hcov : ZLattice.covolume L volume = 1 / (N : ℝ) := covolume_span_bohrBasis hNpos ξ
  have hmink : (∏ i : Fin (r + 1), lam i) * (2 ^ (r + 1) * δ * η ^ r) ≤
      2 ^ (r + 1) * (1 / (N : ℝ)) := by
    have hm := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume hKs
    rw [volume_real_bohrBody hδ hη, hcov] at hm
    have hpow_dim : (2 : ℝ) ^ finrank ℝ (Fin (r + 1) → ℝ) = 2 ^ (r + 1) := by rw [hdim]
    rw [hpow_dim] at hm
    have hprod : ∏ i : Fin (r + 1), lam i =
        ∏ i : Fin (finrank ℝ (Fin (r + 1) → ℝ)), ZLattice.successiveMin L K i :=
      edim.prod_comp (ZLattice.successiveMin L K)
    rwa [← hprod] at hm
  have hprod_pos : 0 < ∏ i : Fin (r + 1), lam i :=
    Finset.prod_pos fun i _ ↦ hlam_pos i
  have hpow2 : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  have hmink1 : (∏ i : Fin (r + 1), lam i) * (δ * η ^ r) ≤ 1 / (N : ℝ) := by
    have h2 : 2 ^ (r + 1) * ((∏ i : Fin (r + 1), lam i) * (δ * η ^ r)) ≤
        2 ^ (r + 1) * (1 / (N : ℝ)) := by
      linarith [hmink]
    exact le_of_mul_le_mul_left h2 hpow2
  have hmink2 : (N : ℝ) * δ * η ^ r ≤ (∏ i : Fin (r + 1), lam i)⁻¹ := by
    rw [← one_div, le_div_iff₀ hprod_pos]
    have hmul : ((∏ i : Fin (r + 1), lam i) * (δ * η ^ r)) * (N : ℝ) ≤ (1 / (N : ℝ)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hmink1 hNpos.le
    rw [one_div_mul_cancel hNpos.ne'] at hmul
    linarith
  have hvol_bound : (∏ i : Fin (r + 1), lam i)⁻¹ ≤ (P.volume : ℝ) := by
    rw [← Finset.prod_inv_distrib, AddCommGroup.CenteredProgression.volume_def]
    push_cast
    refine Finset.prod_le_prod₀ (fun i _ ↦ (inv_pos.mpr (hlam_pos i)).le) fun i _ ↦ ?_
    have hlt : 1 / lam i < (⌊1 / lam i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / lam i)
    have hfl0 : (0 : ℝ) ≤ ⌊1 / lam i⌋₊ := Nat.cast_nonneg _
    rw [one_div] at hlt
    change (lam i)⁻¹ ≤ 2 * (⌊1 / lam i⌋₊ : ℝ) + 1
    have hfl' : (⌊(lam i)⁻¹⌋₊ : ℝ) = (⌊1 / lam i⌋₊ : ℝ) := by rw [one_div]
    rw [← hfl']
    linarith
  have hcard_bound : (N : ℝ) * δ * η ^ r ≤ (#P.toFinset : ℝ) := by
    rw [hcard_eq]
    exact hmink2.trans hvol_bound
  exact ⟨P, rfl, hKProper, hsub, hcard_eq, hcard_bound⟩

/-- **Lattice-Minkowski proper centered GAP in a Bohr set (`1`-proper form)**: for any `N ≥ 1`,
finite character set `Γ : Finset (AddChar (ZMod N) ℂ)`, and `ρ > 0`, there exists a proper
centered progression `P` of formal dimension `#Γ + 1` with `P.toFinset ⊆ bohrFinset Γ ρ`,
`#P.toFinset = P.volume`, and `#P.toFinset ≥ N * δ * η ^ #Γ` where `δ = 1 / (3 * (#Γ + 1))` and
`η = min δ (ρ / (2 * π * (#Γ + 1)))`. -/
theorem exists_centeredProgression_subset_bohrFinset
    {N : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ P : AddCommGroup.CenteredProgression (ZMod N),
      P.dim = #Γ + 1 ∧
      P.IsProper ∧
      P.toFinset ⊆ bohrFinset Γ ρ ∧
      #P.toFinset = P.volume ∧
      (N : ℝ) * (1 / (3 * ((#Γ : ℝ) + 1))) *
        (min (1 / (3 * ((#Γ : ℝ) + 1))) (ρ / (2 * Real.pi * ((#Γ : ℝ) + 1)))) ^ #Γ ≤
        (#P.toFinset : ℝ) := by
  obtain ⟨P, hdim, hk, hsub, hcard_eq, hcard_bd⟩ :=
    exists_kProper_centeredProgression_subset_bohrFinset Γ hρ (k := 1) le_rfl
  rw [AddCommGroup.CenteredProgression.isKProper_one_iff] at hk
  rw [AddCommGroup.CenteredProgression.dilate_one] at hsub
  simp only [Nat.cast_one, mul_one] at hcard_bd
  exact ⟨P, hdim, hk, hsub, hcard_eq, hcard_bd⟩

/-! ### Base-Case and Radius-Sharpness Witnesses -/

/-- For the empty frequency set `Γ = ∅` and any `ρ : ℝ`, the Bohr set `bohrFinset ∅ ρ` equals
`Finset.univ`. -/
theorem bohrFinset_empty_eq_univ {N : ℕ} [NeZero N] {ρ : ℝ} :
    bohrFinset (∅ : Finset (AddChar (ZMod N) ℂ)) ρ = Finset.univ := by
  ext x
  simp

/-- Base-case `Γ = ∅` witness: for any `ρ : ℝ`, the explicit `1`-dimensional centered progression
`{-L, …, L}` with step `1` and `L = (N - 1) / 2` in `ZMod N` is proper, lies inside
`bohrFinset ∅ ρ`, and has cardinality `2 * ((N - 1) / 2) + 1 ≥ N - 1`. -/
theorem exists_proper_centeredProgression_bohrFinset_empty
    {N : ℕ} [NeZero N] {ρ : ℝ} :
    ∃ P : AddCommGroup.CenteredProgression (ZMod N),
      P.dim = 1 ∧
      P.IsProper ∧
      P.toFinset ⊆ bohrFinset (∅ : Finset (AddChar (ZMod N) ℂ)) ρ ∧
      #P.toFinset = 2 * ((N - 1) / 2) + 1 ∧
      N - 1 ≤ #P.toFinset := by
  let P : AddCommGroup.CenteredProgression (ZMod N) := ⟨1, fun _ ↦ 1, fun _ ↦ (N - 1) / 2⟩
  have hProper : P.IsProper := by
    rw [AddCommGroup.CenteredProgression.isProper_def]
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heval
    have hm₁ := (AddCommGroup.CenteredProgression.mem_box.mp hℓ₁) 0
    have hm₂ := (AddCommGroup.CenteredProgression.mem_box.mp hℓ₂) 0
    have hsub : (ℓ₁ 0 - ℓ₂ 0 : ℤ).cast = (0 : ZMod N) := by
      have hev : (ℓ₁ 0 • (1 : ZMod N)) = (ℓ₂ 0 • (1 : ZMod N)) := by
        rw [AddCommGroup.CenteredProgression.eval_def,
          AddCommGroup.CenteredProgression.eval_def] at heval
        simpa [P, Fin.sum_univ_one] using heval
      simp only [zsmul_eq_mul, mul_one] at hev
      rw [Int.cast_sub, hev, sub_self]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (ℓ₁ 0 - ℓ₂ 0) N).mp hsub
    have hbd : |ℓ₁ 0 - ℓ₂ 0| < (N : ℤ) := by
      have hN1 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      have hdiv : 2 * ((N - 1) / 2) ≤ N - 1 := Nat.mul_div_le (N - 1) 2
      have h1 : |ℓ₁ 0| ≤ (((N - 1) / 2 : ℕ) : ℤ) := hm₁
      have h2 : |ℓ₂ 0| ≤ (((N - 1) / 2 : ℕ) : ℤ) := hm₂
      have hdivZ : (2 : ℤ) * (((N - 1) / 2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by omega
      calc
        |ℓ₁ 0 - ℓ₂ 0| ≤ |ℓ₁ 0| + |ℓ₂ 0| := abs_sub _ _
        _ ≤ (((N - 1) / 2 : ℕ) : ℤ) + (((N - 1) / 2 : ℕ) : ℤ) := add_le_add h1 h2
        _ = 2 * (((N - 1) / 2 : ℕ) : ℤ) := by ring
        _ < (N : ℤ) := by omega
    have hdiff0 : ℓ₁ 0 - ℓ₂ 0 = 0 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [hq]
      · have hN1 : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
        have habs : (N : ℤ) ≤ |ℓ₁ 0 - ℓ₂ 0| := by
          rw [hq, abs_mul, abs_of_pos hN1]
          have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
          nlinarith
        omega
    ext j
    rw [Fin.eq_zero j]
    omega
  have hcard : #P.toFinset = 2 * ((N - 1) / 2) + 1 := by
    rw [hProper.card_toFinset_eq_volume, AddCommGroup.CenteredProgression.volume_def]
    simp [P]
  have hge : N - 1 ≤ #P.toFinset := by
    rw [hcard]
    omega
  refine ⟨P, rfl, hProper, ?_, hcard, hge⟩
  rw [bohrFinset_empty_eq_univ]
  exact Finset.subset_univ _

private lemma norm_exp_two_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin x| := by
  have hsq :
      ‖Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin x|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    rw [Real.cos_two_mul, Real.sin_two_mul, mul_pow, sq_abs]
    have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (Real.cos x), sq_nonneg (Real.sin x)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Concrete `ZMod 4` witness: for `0 ≤ ρ < √2`, the Bohr set of the fundamental character
`zmodAddEquiv 1` on `ZMod 4` collapses to `{0}`. -/
theorem bohrFinset_singleton_zmod_four_eq_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.sqrt 2) :
    bohrFinset {zmodAddEquiv (1 : ZMod 4)} ρ = {0} := by
  ext x
  rw [mem_bohrFinset_iff, Finset.mem_singleton]
  constructor
  · intro hx
    have h1 := hx (zmodAddEquiv (1 : ZMod 4)) (Finset.mem_singleton_self _)
    have h1I : (zmodAddEquiv (1 : ZMod 4)) (1 : ZMod 4) = Complex.I := by
      rw [zmodAddEquiv_apply]
      change (zmod 4 ((1 : ℤ) : ZMod 4) ((1 : ℤ) : ZMod 4) : ℂ) = Complex.I
      rw [zmod_intCast, Circle.coe_exp]
      have hdiv : ((2 * Real.pi * ((1 : ℤ) * (1 : ℤ) / (4 : ℕ)) : ℝ) : ℂ) * Complex.I =
          Real.pi / 2 * Complex.I := by push_cast; ring
      rw [hdiv, Complex.exp_pi_div_two_mul_I]
    fin_cases x
    · rfl
    · have hnorm : ‖Complex.I - (1 : ℂ)‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.I_re, Complex.one_re, Complex.sub_im,
          Complex.I_im, Complex.one_im]
        norm_num
      change ‖(zmodAddEquiv (1 : ZMod 4)) (1 : ZMod 4) - 1‖ ≤ ρ at h1
      rw [h1I, hnorm] at h1
      linarith
    · have hval : (zmodAddEquiv (1 : ZMod 4)) (2 : ZMod 4) = -1 := by
        have h2 : (2 : ZMod 4) = 1 + 1 := rfl
        rw [h2, map_add_eq_mul, h1I]
        simp
      change ‖(zmodAddEquiv (1 : ZMod 4)) (2 : ZMod 4) - 1‖ ≤ ρ at h1
      rw [hval] at h1
      have hsq : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      norm_num at h1
      linarith
    · have hval : (zmodAddEquiv (1 : ZMod 4)) (3 : ZMod 4) = -Complex.I := by
        have h3 : (3 : ZMod 4) = (1 : ZMod 4) + (1 : ZMod 4) + (1 : ZMod 4) := rfl
        rw [h3, map_add_eq_mul, map_add_eq_mul, h1I]
        calc
          Complex.I * Complex.I * Complex.I = (-1) * Complex.I := by rw [Complex.I_mul_I]
          _ = -Complex.I := by ring
      have hnorm : ‖-Complex.I - (1 : ℂ)‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.one_re, Complex.sub_im,
          Complex.neg_im, Complex.I_im, Complex.one_im]
        norm_num
      change ‖(zmodAddEquiv (1 : ZMod 4)) (3 : ZMod 4) - 1‖ ≤ ρ at h1
      rw [hval, hnorm] at h1
      linarith
  · rintro rfl ψ hψ
    rw [Finset.mem_singleton.mp hψ, map_zero_eq_one, sub_self, norm_zero]
    exact hρ0

/-- Small-radius collapse on `ZMod N`: for `2 ≤ N` and `0 ≤ ρ < 4 / N`, the Bohr set of the
fundamental character `zmodAddEquiv 1` on `ZMod N` reduces to `{0}`. -/
theorem bohrFinset_singleton_one_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 4 / (N : ℝ)) :
    bohrFinset {zmodAddEquiv (1 : ZMod N)} ρ = {0} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  ext x
  rw [mem_bohrFinset_iff, Finset.mem_singleton]
  constructor
  · intro hx
    have h1 := hx (zmodAddEquiv (1 : ZMod N)) (Finset.mem_singleton_self _)
    by_contra hx0
    have hm_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx0 (by
      rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
    have hm_lt : x.val < N := ZMod.val_lt x
    have hval : (zmodAddEquiv (1 : ZMod N)) x =
        Complex.exp ((2 * (Real.pi * (x.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) := by
      have hx_cast : ((x.val : ℤ) : ZMod N) = x := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have h1_cast : ((1 : ℤ) : ZMod N) = (1 : ZMod N) := Int.cast_one
      conv_lhs => rw [← hx_cast, ← h1_cast, zmodAddEquiv_apply]
      change (zmod N ((1 : ℤ) : ZMod N) ((x.val : ℤ) : ZMod N) : ℂ) = _
      rw [zmod_intCast, Circle.coe_exp]
      congr 1
      push_cast
      ring
    rw [hval, norm_exp_two_mul_I_sub_one] at h1
    have hsin_lb : 2 / (N : ℝ) ≤ |Real.sin (Real.pi * (x.val : ℝ) / (N : ℝ))| := by
      rcases le_or_gt (2 * x.val) N with hle | hgt
      · have hx1 : 0 ≤ Real.pi * (x.val : ℝ) / (N : ℝ) := by positivity
        have hx2 : Real.pi * (x.val : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hNpos zero_lt_two]
          have hleR : (2 : ℝ) * (x.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
          nlinarith [Real.pi_pos]
        have hms := Real.mul_le_sin hx1 hx2
        have hsin_nn : 0 ≤ Real.sin (Real.pi * (x.val : ℝ) / (N : ℝ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hx1 (by linarith [Real.pi_pos])
        rw [abs_of_nonneg hsin_nn]
        have hfrac :
            2 / Real.pi * (Real.pi * (x.val : ℝ) / (N : ℝ)) = 2 * (x.val : ℝ) / (N : ℝ) := by
          field_simp [Real.pi_pos.ne']
        have hx_ge1 : (1 : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast hm_pos
        have h2 : 2 / (N : ℝ) ≤ 2 * (x.val : ℝ) / (N : ℝ) := by
          gcongr
          linarith
        linarith
      · set m' : ℕ := N - x.val
        have hm'_pos : 0 < m' := Nat.sub_pos_of_lt hm_lt
        have hle' : 2 * m' ≤ N := by omega
        have hx1 : 0 ≤ Real.pi * (m' : ℝ) / (N : ℝ) := by positivity
        have hx2 : Real.pi * (m' : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hNpos zero_lt_two]
          have hleR : (2 : ℝ) * (m' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle'
          nlinarith [Real.pi_pos]
        have hms := Real.mul_le_sin hx1 hx2
        have hsin_eq : Real.sin (Real.pi * (x.val : ℝ) / (N : ℝ)) =
            Real.sin (Real.pi * (m' : ℝ) / (N : ℝ)) := by
          have hm'_cast : (m' : ℝ) = (N : ℝ) - (x.val : ℝ) := by
            exact_mod_cast Nat.cast_sub hm_lt.le
          have harg : Real.pi * (x.val : ℝ) / (N : ℝ) =
              Real.pi - Real.pi * (m' : ℝ) / (N : ℝ) := by
            rw [hm'_cast]; field_simp [hNpos.ne']; ring
          rw [harg, Real.sin_pi_sub]
        have hsin_nn : 0 ≤ Real.sin (Real.pi * (m' : ℝ) / (N : ℝ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hx1 (by linarith [Real.pi_pos])
        rw [hsin_eq, abs_of_nonneg hsin_nn]
        have hfrac :
            2 / Real.pi * (Real.pi * (m' : ℝ) / (N : ℝ)) = 2 * (m' : ℝ) / (N : ℝ) := by
          field_simp [Real.pi_pos.ne']
        have hm'_ge1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_pos
        have h2 : 2 / (N : ℝ) ≤ 2 * (m' : ℝ) / (N : ℝ) := by
          gcongr
          linarith
        linarith
    have h4 : 4 / (N : ℝ) ≤ 2 * |Real.sin (Real.pi * (x.val : ℝ) / (N : ℝ))| := by
      have h2eq : 2 * (2 / (N : ℝ)) = 4 / (N : ℝ) := by ring
      linarith
    linarith
  · rintro rfl ψ hψ
    rw [Finset.mem_singleton.mp hψ, map_zero_eq_one, sub_self, norm_zero]
    exact hρ0

/-- Radius-necessity witness: no constant `c > 0` independent of `ρ` can guarantee
`#(bohrFinset Γ ρ) ≥ c * N` (nor `#P.toFinset ≥ c * N` for a progression
`P.toFinset ⊆ bohrFinset Γ ρ`) even for `#Γ = 1`. -/
theorem not_exists_uniform_bohrFinset_card_lower_bound :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ)) {ρ : ℝ},
        0 < ρ → #Γ = 1 → c * (N : ℝ) ≤ (#(bohrFinset Γ ρ) : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  let N : ℕ := max 2 (Nat.ceil (2 / c))
  have hN2 : 2 ≤ N := le_max_left _ _
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : 2 / c ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (2 / c)))
  have hcN : 2 ≤ c * (N : ℝ) := by
    rwa [div_le_iff₀ hc, mul_comm] at hN_ge
  let Γ : Finset (AddChar (ZMod N) ℂ) := {zmodAddEquiv (1 : ZMod N)}
  have hΓ : #Γ = 1 := Finset.card_singleton _
  let ρ : ℝ := 2 / (N : ℝ)
  have hρ0 : 0 < ρ := by positivity
  have hρ4 : ρ < 4 / (N : ℝ) := by
    dsimp only [ρ]
    gcongr
    norm_num
  have hbohr : bohrFinset Γ ρ = {0} := bohrFinset_singleton_one_eq_zero hN2 hρ0.le hρ4
  have hle := hbound N Γ hρ0 hΓ
  rw [hbohr, Finset.card_singleton, Nat.cast_one] at hle
  linarith

end AddChar
