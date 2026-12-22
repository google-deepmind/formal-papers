module

public import PaperLib.Combinatorics.Additive.SubspaceCovering
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semifield

import PaperLib.Combinatorics.Additive.CoordCompression
import PaperLib.Combinatorics.Additive.DownsetBrunnMinkowski
import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
import PaperLib.Combinatorics.Additive.GeneralizedProgression.Freiman
import PaperLib.Probability.ArakInequality.GapGeometry
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Freiman–Bilu Subspace Covering Theorem on Integer Lattices

This module proves the Freiman–Bilu subspace covering theorem on finite subsets of `Fin d → ℤ`
(Bilu 1999; Green and Tao 2006) unconditionally under standard Lean axioms, together with an
explicit `m = 1` bound and a sharp threshold obstruction at `δ = 0` for all `1 ≤ m ≤ d`.

1. **Unconditional `m = 1` case (`PaperLib.Int.freiman_bilu_subspace_dim_one`)**: for any
   `d : ℕ` and `δ > 0`, every finite subset `A ⊆ Fin d → ℤ` with `#(A + A) < (2 - δ) * #A` has
   cardinality at most `⌊1 / δ⌋₊` and is covered by `⌊1 / δ⌋₊` parallel `0`-dimensional
   subspaces of `Fin d → ℝ`.
2. **Threshold sharpness at `δ = 0` (`PaperLib.Int.not_freiman_bilu_subspace_at_threshold`)**:
   for all `1 ≤ m ≤ d` and every `K : ℕ`, the embedded integer cube
   `{0, ..., K} ^ m × {0} ^ (d - m)` satisfies `#(A + A) < 2 ^ m * #A` yet is not covered by `K`
   parallel `(m - 1)`-dimensional subspaces of `Fin d → ℝ`.
3. **Freiman–Bilu subspace covering theorem (`PaperLib.Int.freiman_bilu_subspace_covering`)**:
   for all `1 ≤ m ≤ d` and `δ > 0`, there exists `K : ℕ` such that every `A : Finset (Fin d → ℤ)`
   with `#(A + A) < (2 ^ m - δ) * #A` has `A.image Int.castRealVec` covered by `K` parallel
   subspaces of dimension at most `m - 1`. The proof combines Freiman's theorem for torsion-free
   abelian groups, `2`-proper centered-progression compression, coordinate pullback and
   box-preserving downward compression, and the down-set slicing discrete Brunn–Minkowski bound.

## Main results

* `PaperLib.Int.freiman_bilu_subspace_dim_one`: explicit `m = 1` Freiman–Bilu covering bound
  under standard Lean axioms.
* `PaperLib.Int.not_freiman_bilu_subspace_at_threshold`: `δ = 0` integer-cube obstruction for
  all `1 ≤ m ≤ d` under standard Lean axioms.
* `PaperLib.Int.freiman_bilu_subspace_covering`: unconditional Freiman–Bilu subspace covering
  theorem under standard Lean axioms.

## References

* Y. Bilu, "Structure of sets with small sumset", *Astérisque* **258** (1999), 77–108.
* B. Green and T. Tao, "Compressions, convex geometry and the Freiman–Bilu theorem",
  *Q. J. Math.* **57** (2006), no. 4, 495–504, Theorem 1.2.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open Int
open scoped Finset Pointwise

namespace PaperLib.Int

section UnconditionalBaseCaseAndSharpness

/-- **Unconditional `m = 1` case of Freiman–Bilu subspace covering**: for every `d : ℕ` and
`δ > 0`, taking `K := ⌊1 / δ⌋₊` ensures that any `A : Finset (Fin d → ℤ)` satisfying
`#(A + A) < (2 - δ) * #A` has `A.image Int.castRealVec` covered by at most `K` parallel
`0`-dimensional subspaces of `Fin d → ℝ`. -/
theorem freiman_bilu_subspace_dim_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ (A : Finset (Fin d → ℤ)),
      (#(A + A) : ℝ) < (2 - δ) * (#A : ℝ) →
      Set.IsCoveredByParallelSubspaces ⌊1 / δ⌋₊ 0
        ((A.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  intro A hAA
  rw [Set.isCoveredByParallelSubspaces_zero_right_iff]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, Nat.zero_le _, by simp⟩
  · have hCD : 2 * #A - 1 ≤ #(A + A) := by
      simpa [two_mul] using cauchy_davenport_of_isAddTorsionFree hA hA
    have hCDr : (2 : ℝ) * (#A : ℝ) - 1 ≤ (#(A + A) : ℝ) := by
      have h1 : ((2 * #A - 1 : ℕ) : ℝ) ≤ (#(A + A) : ℝ) := Nat.cast_le.mpr hCD
      have hpos : 1 ≤ 2 * #A := by have := hA.card_pos; omega
      rwa [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
    have hlt_inv : (#A : ℝ) < 1 / δ := by
      have hmul : δ * (#A : ℝ) < 1 := by linarith
      exact (lt_div_iff₀ hδ).mpr (by linarith)
    refine ⟨A.image Int.castRealVec, ?_, Set.Subset.rfl⟩
    rw [Int.card_image_castRealVec]
    have hlt_nat : #A < ⌊1 / δ⌋₊ + 1 := by
      exact_mod_cast hlt_inv.trans (Nat.lt_floor_add_one (1 / δ))
    exact Nat.le_of_lt_succ hlt_nat

/-- **Sharpness at `δ = 0` for all `1 ≤ m ≤ d`**: for every `1 ≤ m ≤ d` and every `K : ℕ`,
there exists a finite subset `A ⊆ Fin d → ℤ` satisfying `#(A + A) < 2 ^ m * #A` whose real
embedding `A.image Int.castRealVec` is not covered by `K` parallel `(m - 1)`-dimensional
subspaces of `Fin d → ℝ`. -/
theorem not_freiman_bilu_subspace_at_threshold {d m K : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    ∃ A : Finset (Fin d → ℤ),
      (#(A + A) : ℝ) < (2 : ℝ) ^ m * (#A : ℝ) ∧
      Set.NotCoveredByParallelSubspaces K (m - 1)
        ((A.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  classical
  let box : ℕ → Finset (Fin d → ℤ) := fun L ↦
    Fintype.piFinset fun i : Fin d ↦
      if i.val < m then Finset.Icc (0 : ℤ) (L : ℤ) else {0}
  let A : Finset (Fin d → ℤ) := box K
  have hbox_card : ∀ L : ℕ, #(box L) = (L + 1) ^ m := by
    intro L
    dsimp only [box]
    rw [Fintype.card_piFinset]
    have h1 : ∀ i : Fin d,
        #(if i.val < m then Finset.Icc (0 : ℤ) (L : ℤ) else ({0} : Finset ℤ)) =
          if i.val < m then L + 1 else 1 := fun i ↦ by
      split_ifs
      · rw [Int.card_Icc]; omega
      · simp
    simp only [h1, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    have hfilter_card : #(Finset.univ.filter fun i : Fin d ↦ i.val < m) = m := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
        (fun (i : Fin d) hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
        ?_ ?_ ?_).trans (Finset.card_fin m)
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := m)) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hmd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    rw [hfilter_card]
  have hsum_sub : A + A ⊆ box (2 * K) := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hv
    dsimp only [A, box] at ha hb ⊢
    rw [Fintype.mem_piFinset] at ha hb ⊢
    intro i
    have hai := ha i; have hbi := hb i
    rw [Pi.add_apply]
    split_ifs at hai hbi ⊢ with hi
    · rw [Finset.mem_Icc] at hai hbi ⊢
      push_cast; omega
    · simp_all
  have hAA_lt : (#(A + A) : ℝ) < (2 : ℝ) ^ m * (#A : ℝ) := by
    have hnat_le : #(A + A) ≤ (2 * K + 1) ^ m :=
      (Finset.card_le_card hsum_sub).trans_eq (hbox_card (2 * K))
    have hpow_lt : (2 * K + 1) ^ m < (2 * (K + 1)) ^ m :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    have hA_eq : #A = (K + 1) ^ m := hbox_card K
    have hmul : (2 * (K + 1)) ^ m = 2 ^ m * #A := by rw [Nat.mul_pow, hA_eq]
    have hnat_lt : #(A + A) < 2 ^ m * #A := (hnat_le.trans_lt hpow_lt).trans_eq hmul
    exact_mod_cast hnat_lt
  refine ⟨A, hAA_lt, ?_⟩
  rw [Set.notCoveredByParallelSubspaces_iff]
  rintro ⟨W, S, hWdim, hScard, hcov⟩
  let ι : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v i ↦ if hi : i.val < m then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases hi : i.val < m <;> simp [hi]
      map_smul' := fun r v ↦ by ext i; by_cases hi : i.val < m <;> simp [hi] }
  let π : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v j ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hmd⟩
      map_add' := fun u v ↦ rfl
      map_smul' := fun r v ↦ rfl }
  have hι_inj : Function.Injective ι := by
    intro u v huv
    ext j
    have h := congrFun huv ⟨j.val, lt_of_lt_of_le j.isLt hmd⟩
    simpa [ι, j.isLt] using h
  have hπι : ∀ v : Fin m → ℝ, π (ι v) = v := by
    intro v; ext j; simp [π, ι, j.isLt]
  let W' : Submodule ℝ (Fin m → ℝ) := W.comap ι
  have hW'dim : Module.finrank ℝ W' ≤ m - 1 := by
    have hinj : Function.Injective (ι.comp W'.subtype) :=
      hι_inj.comp Subtype.coe_injective
    have hfin : Module.finrank ℝ (LinearMap.range (ι.comp W'.subtype)) =
        Module.finrank ℝ W' := LinearMap.finrank_range_of_inj hinj
    have hle : LinearMap.range (ι.comp W'.subtype) ≤ W := by
      rintro _ ⟨⟨w, hw⟩, rfl⟩; exact hw
    have hWle := Submodule.finrank_mono hle
    omega
  have hW'ne : W' ≠ ⊤ := by
    intro htop
    have : Module.finrank ℝ W' = m := by rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  have hex_f : ∃ f : (Fin m → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ W' ≤ LinearMap.ker f :=
    Submodule.exists_le_ker_of_lt_top W' hW'ne.lt_top
  obtain ⟨f, hf0, hWker⟩ := hex_f
  have hex_j : ∃ j₀ : Fin m, f (Pi.single j₀ (1 : ℝ)) ≠ 0 := by
    by_contra! hzero
    apply hf0
    apply LinearMap.ext
    intro v
    have hvsum : v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvsum, map_sum]
    simp [hzero]
  obtain ⟨j₀, hj₀⟩ := hex_j
  let e_z : Fin d → ℤ := Pi.single ⟨j₀.val, lt_of_lt_of_le j₀.isLt hmd⟩ (1 : ℤ)
  let pts : ℕ → Fin d → ℤ := fun t ↦ t • e_z
  have hpts_A : ∀ t : ℕ, t ≤ K → pts t ∈ A := by
    intro t ht
    dsimp only [A, box]
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · rw [Finset.mem_Icc]
      by_cases hji : i = ⟨j₀.val, lt_of_lt_of_le j₀.isLt hmd⟩
      · subst hji; simp [pts, e_z]; omega
      · simp [pts, e_z, hji]
    · have hne : i ≠ ⟨j₀.val, lt_of_lt_of_le j₀.isLt hmd⟩ := by
        intro heq; apply hi; rw [heq]; exact j₀.isLt
      simp [pts, e_z, hne]
  have hA_range : ∀ a ∈ A, Int.castRealVec a = ι (π (Int.castRealVec a)) := by
    intro a ha
    dsimp only [A, box] at ha
    rw [Fintype.mem_piFinset] at ha
    ext i
    have hai := ha i
    simp only [ι, π, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hi
    · rfl
    · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hai
      simp [Int.castRealVec_apply, hai]
  have hval_sub : ∀ s ∈ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A,
      Int.castRealVec a₁ ∈ (s +ᵥ (W : Set (Fin d → ℝ))) →
      Int.castRealVec a₂ ∈ (s +ᵥ (W : Set (Fin d → ℝ))) →
      f (π (Int.castRealVec a₁)) = f (π (Int.castRealVec a₂)) := by
    intro s _ a₁ ha₁ a₂ ha₂ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩
    dsimp only at h1 h2
    simp only [vadd_eq_add] at h1 h2
    have hdiff_W : Int.castRealVec a₁ - Int.castRealVec a₂ ∈ W := by
      have : Int.castRealVec a₁ - Int.castRealVec a₂ = w₁ - w₂ := by
        rw [← h1, ← h2, add_sub_add_left_eq_sub]
      rw [this]
      exact W.sub_mem hw₁ hw₂
    have hdiff_ι : ι (π (Int.castRealVec a₁) - π (Int.castRealVec a₂)) ∈ W := by
      rwa [map_sub, ← hA_range a₁ ha₁, ← hA_range a₂ ha₂]
    have hker : π (Int.castRealVec a₁) - π (Int.castRealVec a₂) ∈ LinearMap.ker f :=
      hWker hdiff_ι
    exact sub_eq_zero.mp (by rwa [← map_sub])
  let coverSet : Finset ℝ :=
    S.biUnion fun s ↦
      if h : ∃ a ∈ A, Int.castRealVec a ∈ (s +ᵥ (W : Set (Fin d → ℝ))) then
        {f (π (Int.castRealVec h.choose))}
      else ∅
  have hcoverSet_card : #coverSet ≤ K := by
    refine (Finset.card_biUnion_le.trans ?_).trans hScard
    calc ∑ s ∈ S,
          #(if h : ∃ a ∈ A, Int.castRealVec a ∈ (s +ᵥ (W : Set (Fin d → ℝ))) then
              ({f (π (Int.castRealVec h.choose))} : Finset ℝ) else ∅)
        ≤ ∑ _s ∈ S, 1 := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> simp
      _ = #S := by simp
  have hpts_img : ((Finset.range (K + 1)).image
      fun t : ℕ ↦ f (π (Int.castRealVec (pts t)))) ⊆ coverSet := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    have htK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hpt_A := hpts_A t htK
    have hpt_mem : Int.castRealVec (pts t) ∈ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ)) :=
      hcov (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hpt_A))
    obtain ⟨s, hsS, w, hwW, hsw⟩ := Set.mem_add.mp hpt_mem
    have hmem_s : Int.castRealVec (pts t) ∈ (s +ᵥ (W : Set (Fin d → ℝ))) :=
      ⟨w, hwW, by simpa [vadd_eq_add] using hsw⟩
    have hex_s : ∃ a ∈ A, Int.castRealVec a ∈ (s +ᵥ (W : Set (Fin d → ℝ))) :=
      ⟨pts t, hpt_A, hmem_s⟩
    refine Finset.mem_biUnion.mpr ⟨s, hsS, ?_⟩
    rw [dite_eq_left hex_s, Finset.mem_singleton]
    exact hval_sub s hsS (pts t) hpt_A hex_s.choose hex_s.choose_spec.1 hmem_s
      hex_s.choose_spec.2
  have hpts_inj : Function.Injective fun t : ℕ ↦ f (π (Int.castRealVec (pts t))) := by
    intro t₁ t₂ heq
    have hval : ∀ t : ℕ, f (π (Int.castRealVec (pts t))) =
        (t : ℝ) * f (Pi.single j₀ (1 : ℝ)) := by
      intro t
      have hpi : π (Int.castRealVec (pts t)) = (t : ℝ) • Pi.single j₀ (1 : ℝ) := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [π, pts, e_z]
        · have hjne : (⟨j.val, lt_of_lt_of_le j.isLt hmd⟩ : Fin d) ≠
              ⟨j₀.val, lt_of_lt_of_le j₀.isLt hmd⟩ := by
            intro h
            have hv : (⟨j.val, lt_of_lt_of_le j.isLt hmd⟩ : Fin d).val =
                (⟨j₀.val, lt_of_lt_of_le j₀.isLt hmd⟩ : Fin d).val := congrArg Fin.val h
            exact hj (Fin.ext hv)
          simp [π, pts, e_z, hj, hjne]
      rw [hpi, map_smul, smul_eq_mul]
    dsimp only at heq
    rw [hval t₁, hval t₂] at heq
    exact Nat.cast_injective (mul_right_cancel₀ hj₀ heq)
  have hcard_lt : K + 1 ≤ K := by
    calc K + 1 = #((Finset.range (K + 1)).image
          fun t : ℕ ↦ f (π (Int.castRealVec (pts t)))) := by
          rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_range]
      _ ≤ #coverSet := Finset.card_le_card hpts_img
      _ ≤ K := hcoverSet_card
  omega

end UnconditionalBaseCaseAndSharpness

section FreimanBiluTheorem

private lemma kProperCompressionBound_mono (s : ℕ) :
    Monotone (AddCommGroup.CenteredProgression.kProperCompressionBound s) :=
  monotone_nat_of_le_succ fun d ↦ by
    rw [AddCommGroup.CenteredProgression.kProperCompressionBound_succ]
    exact Nat.le_mul_of_pos_left _
      (Nat.mul_pos
        (AddCommGroup.GeneralizedProgression.one_le_singleStepCompressionBound (d + 1))
        (Nat.one_le_pow _ _ (le_max_left 1 s)))

private lemma coord_two_pullback {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Q : AddCommGroup.CenteredProgression G} (hQ : Q.IsKProper 2)
    {A : Finset G} (hA : A ⊆ Q.toFinset) :
    let B₀ : Finset (Fin Q.dim → ℤ) := A.image (Q.coord 2)
    #B₀ = #A ∧
      #(B₀ + B₀) = #(A + A) ∧
      ∀ x ∈ B₀, ∀ j : Fin Q.dim, -(Q.length j : ℤ) ≤ x j ∧ x j ≤ (Q.length j : ℤ) := by
  intro B₀
  have hsub1 : ∀ a ∈ A, a ∈ (Q.dilate 1).toSet := fun a ha ↦ by
    rw [AddCommGroup.CenteredProgression.dilate_one,
      ← AddCommGroup.CenteredProgression.coe_toFinset]
    exact Finset.mem_coe.mpr (hA ha)
  have hsub2 : ∀ a ∈ A, a ∈ (Q.dilate 2).toSet := fun a ha ↦
    Q.toSet_dilate_mono (by decide : 1 ≤ 2) (hsub1 a ha)
  have hcard : #B₀ = #A := by
    refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq ↦ ?_
    calc
      a₁ = Q.eval (Q.coord 2 a₁) := (Q.eval_coord (hsub2 a₁ ha₁)).symm
      _ = Q.eval (Q.coord 2 a₂) := by rw [heq]
      _ = a₂ := Q.eval_coord (hsub2 a₂ ha₂)
  have himg_add : (A + A).image (Q.coord 2) = B₀ + B₀ := by
    ext v
    simp only [B₀, Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      refine ⟨Q.coord 2 a, ⟨a, ha, rfl⟩, Q.coord 2 b, ⟨b, hb, rfl⟩, ?_⟩
      exact (Q.coord_add (hsub1 a ha) (hsub1 b hb) le_rfl hQ).symm
    · rintro ⟨u, ⟨a, ha, rfl⟩, w, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
      exact Q.coord_add (hsub1 a ha) (hsub1 b hb) le_rfl hQ
  have hcard_add : #(B₀ + B₀) = #(A + A) := by
    rw [← himg_add]
    refine Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq ↦ ?_
    have hmem2 : ∀ z ∈ A + A, z ∈ (Q.dilate 2).toSet := fun z hz ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← Q.dilate_toSet_add_dilate_toSet 1 1]
      exact Set.add_mem_add (hsub1 a ha) (hsub1 b hb)
    calc
      z₁ = Q.eval (Q.coord 2 z₁) := (Q.eval_coord (hmem2 z₁ hz₁)).symm
      _ = Q.eval (Q.coord 2 z₂) := by rw [heq]
      _ = z₂ := Q.eval_coord (hmem2 z₂ hz₂)
  have hbox : ∀ x ∈ B₀, ∀ j : Fin Q.dim, -(Q.length j : ℤ) ≤ x j ∧ x j ≤ (Q.length j : ℤ) := by
    intro x hx j
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hEq := Q.coord_eq_coord_of_le (hsub1 a ha) (by decide : 1 ≤ 2) hQ
    rw [hEq]
    have habs := Q.abs_coord_le 1 a j
    simpa [abs_le] using habs
  exact ⟨hcard, hcard_add, hbox⟩

private lemma finrank_span_image_le {d r : ℕ} (T : Finset (Fin r)) (v : Fin r → (Fin d → ℝ)) :
    Module.finrank ℝ (Submodule.span ℝ ((T.image v : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) ≤
      #T := by
  calc
    Module.finrank ℝ (Submodule.span ℝ ((T.image v : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
        ≤ #(T.image v) := by
          simpa using finrank_span_le_card ((T.image v : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
    _ ≤ #T := Finset.card_image_le

/-- **Freiman–Bilu Subspace Covering Theorem** (Y. Bilu, "Structure of sets with small sumset",
*Astérisque* **258** (1999), 77–108; B. Green and T. Tao, "Compressions, convex geometry and the
Freiman–Bilu theorem", *Q. J. Math.* **57** (2006), no. 4, 495–504, Theorem 1.2): for all
integers `1 ≤ m ≤ d` and every real `δ > 0`, there exists `K : ℕ` such that every finite subset
`A ⊆ Fin d → ℤ` satisfying `#(A + A) < (2 ^ m - δ) * #A` has its real embedding
`A.image Int.castRealVec` covered by at most `K` parallel linear subspaces of `Fin d → ℝ` of
dimension at most `m - 1`. -/
theorem freiman_bilu_subspace_covering {d m : ℕ} {δ : ℝ} (hm1 : 1 ≤ m) (_hmd : m ≤ d)
    (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ (A : Finset (Fin d → ℤ)),
      (#(A + A) : ℝ) < ((2 : ℝ) ^ m - δ) * (#A : ℝ) →
      Set.IsCoveredByParallelSubspaces K (m - 1)
        ((A.image Int.castRealVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  classical
  let K₀ : ℝ := (2 : ℝ) ^ m
  let r₀ : ℕ := AddCommGroup.freimanDimBound K₀
  let C_kprop : ℕ := AddCommGroup.CenteredProgression.kProperCompressionBound 2 r₀
  let F : ℝ := (C_kprop : ℝ) * AddCommGroup.freimanCenteredVolBound K₀
  have hC_kprop_pos : (0 : ℝ) < (C_kprop : ℝ) := by
    exact_mod_cast AddCommGroup.CenteredProgression.one_le_kProperCompressionBound 2 r₀
  have hF_pos : 0 < F :=
    mul_pos hC_kprop_pos (AddCommGroup.freimanCenteredVolBound_pos K₀)
  let C_thresh : ℝ := (2 : ℝ) ^ (2 * m) * (m : ℝ) * F / δ
  have hC_thresh_pos : 0 < C_thresh := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    positivity
  let K : ℕ := (max 1 ⌈C_thresh⌉₊) ^ r₀
  refine ⟨K, fun A hAA ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simpa using Set.IsCoveredByParallelSubspaces.empty K (m - 1)
  have hAA_le : (#(A + A) : ℝ) ≤ K₀ * (#A : ℝ) := by
    have hA_nonneg : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    have : ((2 : ℝ) ^ m - δ) * (#A : ℝ) ≤ K₀ * (#A : ℝ) := by
      dsimp only [K₀]
      nlinarith
    exact hAA.le.trans this
  obtain ⟨Q₀, hQ₀_dim, hQ₀_prop, _hQ₀_diff, hQ₀_cov, hQ₀_card⟩ :=
    Finset.exists_proper_centeredProgression_of_doubling hAne hAA_le
  obtain ⟨Q, hQ₀_sub, hQ_2prop, hQ_dim_le, hQ_vol_le⟩ :=
    AddCommGroup.CenteredProgression.exists_isKProper_subset_le_dim (s := 2) (by decide) Q₀
  have hQ_dim : Q.dim ≤ r₀ := hQ_dim_le.trans hQ₀_dim
  have hQ_vol_real : (Q.volume : ℝ) ≤ F * (#A : ℝ) := by
    have hQ₀_vol : (#Q₀.toFinset : ℝ) = (Q₀.volume : ℝ) := by
      exact_mod_cast hQ₀_prop.card_toFinset_eq_volume
    have hC_mono :
        (AddCommGroup.CenteredProgression.kProperCompressionBound 2 Q₀.dim : ℝ) ≤ (C_kprop : ℝ) :=
      Nat.cast_le.mpr (kProperCompressionBound_mono 2 hQ₀_dim)
    have h1 : (Q.volume : ℝ) ≤
        (AddCommGroup.CenteredProgression.kProperCompressionBound 2 Q₀.dim : ℝ) *
          (Q₀.volume : ℝ) := by
      exact_mod_cast hQ_vol_le
    calc
      (Q.volume : ℝ) ≤
          (AddCommGroup.CenteredProgression.kProperCompressionBound 2 Q₀.dim : ℝ) *
            (Q₀.volume : ℝ) := h1
      _ ≤ (C_kprop : ℝ) * (Q₀.volume : ℝ) :=
          mul_le_mul_of_nonneg_right hC_mono (Nat.cast_nonneg _)
      _ = (C_kprop : ℝ) * (#Q₀.toFinset : ℝ) := by rw [hQ₀_vol]
      _ ≤ (C_kprop : ℝ) * (AddCommGroup.freimanCenteredVolBound K₀ * (#A : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ₀_card hC_kprop_pos.le
      _ = F * (#A : ℝ) := by dsimp only [F]; ring
  obtain ⟨x₀, hx₀⟩ := hAne
  let A' : Finset (Fin d → ℤ) := A.image (· - x₀)
  have hA'_sub : A' ⊆ Q.toFinset := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have ha_cov : a ∈ ({x₀} + Q₀.toFinset : Finset (Fin d → ℤ)) := hQ₀_cov x₀ hx₀ ha
    obtain ⟨u, hu, q, hq, hadd⟩ := Finset.mem_add.mp ha_cov
    rw [Finset.mem_singleton] at hu
    rw [hu] at hadd
    have hq_eq : a - x₀ = q := by rw [← hadd]; abel
    rw [hq_eq]
    exact hQ₀_sub hq
  have hA'_card : #A' = #A :=
    Finset.card_image_of_injective A (sub_left_injective)
  have hA'_add_card : #(A' + A') = #(A + A) := by
    have heq : A' + A' = (A + A).image (· - (x₀ + x₀)) := by
      ext z
      simp only [A', Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨a - x₀, ⟨a, ha, rfl⟩, b - x₀, ⟨b, hb, rfl⟩, by abel⟩
    rw [heq]
    exact Finset.card_image_of_injective (A + A) (sub_left_injective)
  obtain ⟨hB₀_card, hB₀_add, hB₀_box⟩ := coord_two_pullback hQ_2prop hA'_sub
  let B₀ : Finset (Fin Q.dim → ℤ) := A'.image (Q.coord 2)
  let shiftVec : Fin Q.dim → ℤ := fun j ↦ (Q.length j : ℤ)
  let B₁ : Finset (Fin Q.dim → ℤ) := B₀.image (· + shiftVec)
  have hB₁_card : #B₁ = #A := by
    rw [Finset.card_image_of_injective B₀ (add_left_injective shiftVec), hB₀_card, hA'_card]
  have hB₁_add : #(B₁ + B₁) = #(A + A) := by
    have heq : B₁ + B₁ = (B₀ + B₀).image (· + (shiftVec + shiftVec)) := by
      ext z
      simp only [B₁, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨a + shiftVec, ⟨a, ha, rfl⟩, b + shiftVec, ⟨b, hb, rfl⟩, by abel⟩
    rw [heq, Finset.card_image_of_injective (B₀ + B₀)
      (add_left_injective (shiftVec + shiftVec)), hB₀_add, hA'_add_card]
  let L : Fin Q.dim → ℕ := fun j ↦ 2 * Q.length j
  have hB₁_box : ∀ x ∈ B₁, ∀ j : Fin Q.dim, 0 ≤ x j ∧ x j ≤ (L j : ℤ) := by
    intro x hx j
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have huj := hB₀_box u hu j
    dsimp only [L, shiftVec, Pi.add_apply]
    push_cast
    omega
  let B : Finset (Fin Q.dim → ℤ) := Finset.fullCoordCompress Q.dim B₁
  have hB_down : Finset.IsDownSet B := Finset.isDownSet_fullCoordCompress Q.dim B₁
  have hB_card : #B = #A := (Finset.card_fullCoordCompress Q.dim B₁).trans hB₁_card
  have hB_add : #(B + B) ≤ #(A + A) :=
    (Finset.card_add_self_fullCoordCompress_le Q.dim B₁).trans_eq hB₁_add
  have hB_box : ∀ x ∈ B, ∀ j : Fin Q.dim, 0 ≤ x j ∧ x j ≤ (L j : ℤ) :=
    PaperLib.Combinatorics.Additive.fullCoordCompress_mem_box hB₁_box
  have hprod_L : (∏ j : Fin Q.dim, ((L j : ℝ) + 1)) = (Q.volume : ℝ) := by
    rw [AddCommGroup.CenteredProgression.volume_def, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [L]
    push_cast
    ring
  let T_large : Finset (Fin Q.dim) :=
    Finset.univ.filter fun j : Fin Q.dim ↦ C_thresh ≤ (L j : ℝ) + 1
  have hT_card : #T_large ≤ m - 1 := by
    by_contra hgt
    have hm_le : m ≤ #T_large := by omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hBM :=
      PaperLib.Combinatorics.Additive.two_pow_mul_card_le_card_add_self_add_box_slice_error
        hB_down hB_box hS_ne
    rw [hS_card, hB_card, hprod_L] at hBM
    have hsum_inv : ∑ i ∈ S, ((L i : ℝ) + 1)⁻¹ ≤ (m : ℝ) * C_thresh⁻¹ := by
      calc
        ∑ i ∈ S, ((L i : ℝ) + 1)⁻¹ ≤ ∑ _i ∈ S, C_thresh⁻¹ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_large : C_thresh ≤ (L i : ℝ) + 1 := (Finset.mem_filter.mp (hS_sub hi)).2
          exact inv_anti₀ hC_thresh_pos hi_large
        _ = (m : ℝ) * C_thresh⁻¹ := by
          rw [Finset.sum_const, hS_card, nsmul_eq_mul]
    have herr_le :
        (2 : ℝ) ^ (2 * m) * (Q.volume : ℝ) * ∑ i ∈ S, ((L i : ℝ) + 1)⁻¹ ≤ δ * (#A : ℝ) := by
      have hfactor : (2 : ℝ) ^ (2 * m) * F * ((m : ℝ) * C_thresh⁻¹) = δ := by
        dsimp only [C_thresh]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hδ.ne', hF_pos.ne', hm_ne]
      calc
        (2 : ℝ) ^ (2 * m) * (Q.volume : ℝ) * ∑ i ∈ S, ((L i : ℝ) + 1)⁻¹
            ≤ (2 : ℝ) ^ (2 * m) * (F * (#A : ℝ)) * ((m : ℝ) * C_thresh⁻¹) := by
              have h1 : (2 : ℝ) ^ (2 * m) * (Q.volume : ℝ) ≤
                  (2 : ℝ) ^ (2 * m) * (F * (#A : ℝ)) :=
                mul_le_mul_of_nonneg_left hQ_vol_real (by positivity)
              have h2 : 0 ≤ ∑ i ∈ S, ((L i : ℝ) + 1)⁻¹ :=
                Finset.sum_nonneg fun _ _ ↦ by positivity
              exact mul_le_mul h1 hsum_inv h2 (by positivity)
        _ = ((2 : ℝ) ^ (2 * m) * F * ((m : ℝ) * C_thresh⁻¹)) * (#A : ℝ) := by ring
        _ = δ * (#A : ℝ) := by rw [hfactor]
    have hBB_lt : (#(B + B) : ℝ) < ((2 : ℝ) ^ m - δ) * (#A : ℝ) :=
      (Nat.cast_le.mpr hB_add).trans_lt hAA
    linarith
  let W : Submodule ℝ (Fin d → ℝ) :=
    Submodule.span ℝ
      ((T_large.image fun j : Fin Q.dim ↦ Int.castRealVec (Q.step j) : Finset (Fin d → ℝ)) :
        Set (Fin d → ℝ))
  have hW_dim : Module.finrank ℝ W ≤ m - 1 :=
    (finrank_span_image_le T_large fun j ↦ Int.castRealVec (Q.step j)).trans hT_card
  let T_small : Finset (Fin Q.dim) := T_largeᶜ
  let boxSmall : Finset ({j : Fin Q.dim // j ∈ T_small} → ℤ) :=
    Fintype.piFinset fun j ↦ Finset.Icc (-(Q.length j.val : ℤ)) (Q.length j.val : ℤ)
  let S_trans : Finset (Fin d → ℝ) :=
    boxSmall.image fun c ↦
      Int.castRealVec x₀ +
        ∑ j : {j : Fin Q.dim // j ∈ T_small}, (c j : ℝ) • Int.castRealVec (Q.step j.val)
  have hS_card : #S_trans ≤ K := by
    have hbox_card : #boxSmall = ∏ j : {j : Fin Q.dim // j ∈ T_small}, (L j.val + 1) := by
      dsimp only [boxSmall]
      rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Int.card_Icc]
      dsimp only [L]
      omega
    have hsmall_le : ∀ j : {j : Fin Q.dim // j ∈ T_small}, L j.val + 1 ≤ max 1 ⌈C_thresh⌉₊ := by
      intro j
      have hj_not : ¬ C_thresh ≤ (L j.val : ℝ) + 1 := by
        have hmem : j.val ∉ T_large := Finset.mem_compl.mp j.property
        simpa [T_large] using hmem
      have hj_lt : (L j.val : ℝ) + 1 < C_thresh := lt_of_not_ge hj_not
      have hj_nat : L j.val + 1 ≤ ⌈C_thresh⌉₊ := by
        exact_mod_cast hj_lt.le.trans (Nat.le_ceil C_thresh)
      exact hj_nat.trans (le_max_right 1 _)
    calc
      #S_trans ≤ #boxSmall := Finset.card_image_le
      _ = ∏ j : {j : Fin Q.dim // j ∈ T_small}, (L j.val + 1) := hbox_card
      _ ≤ ∏ _j : {j : Fin Q.dim // j ∈ T_small}, max 1 ⌈C_thresh⌉₊ :=
          Finset.prod_le_prod fun j _ ↦ hsmall_le j
      _ = (max 1 ⌈C_thresh⌉₊) ^ #T_small := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ (max 1 ⌈C_thresh⌉₊) ^ r₀ := by
          have hT_small_le : #T_small ≤ r₀ :=
            (Finset.card_le_univ T_small).trans (by simpa using hQ_dim)
          exact Nat.pow_le_pow_right (le_max_left 1 _) hT_small_le
  refine ⟨W, S_trans, hW_dim, hS_card, ?_⟩
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have ha'_mem : a - x₀ ∈ Q.toFinset := hA'_sub (Finset.mem_image_of_mem _ ha)
  obtain ⟨ℓ, hℓ_abs, hℓ_eval⟩ := AddCommGroup.CenteredProgression.mem_toFinset.mp ha'_mem
  have hcast_eval :
      Int.castRealVec (a - x₀) = ∑ j : Fin Q.dim, (ℓ j : ℝ) • Int.castRealVec (Q.step j) := by
    rw [← hℓ_eval, AddCommGroup.CenteredProgression.eval_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  let c : {j : Fin Q.dim // j ∈ T_small} → ℤ := fun j ↦ ℓ j.val
  have hc_mem : c ∈ boxSmall := by
    refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_
    exact abs_le.mp (hℓ_abs j.val)
  let s : Fin d → ℝ :=
    Int.castRealVec x₀ +
      ∑ j : {j : Fin Q.dim // j ∈ T_small}, (c j : ℝ) • Int.castRealVec (Q.step j.val)
  let w : Fin d → ℝ := ∑ j ∈ T_large, (ℓ j : ℝ) • Int.castRealVec (Q.step j)
  have hs_mem : s ∈ S_trans := Finset.mem_image_of_mem _ hc_mem
  have hw_mem : w ∈ W := by
    refine W.sum_mem fun j hj ↦ W.smul_mem (ℓ j : ℝ) ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj))
  refine Set.mem_add.mpr ⟨s, Finset.mem_coe.mpr hs_mem, w, hw_mem, ?_⟩
  have hsplit :
      ∑ j : Fin Q.dim, (ℓ j : ℝ) • Int.castRealVec (Q.step j) =
        (∑ j ∈ T_small, (ℓ j : ℝ) • Int.castRealVec (Q.step j)) +
          ∑ j ∈ T_large, (ℓ j : ℝ) • Int.castRealVec (Q.step j) := by
    have hunion : T_small ∪ T_large = Finset.univ := by
      ext j
      simp only [T_small, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
      exact em' _
    have hdisj : Disjoint T_small T_large := disjoint_compl_left
    rw [← hunion, Finset.sum_union hdisj]
  have hsmall_eq :
      ∑ j : {j : Fin Q.dim // j ∈ T_small}, (c j : ℝ) • Int.castRealVec (Q.step j.val) =
        ∑ j ∈ T_small, (ℓ j : ℝ) • Int.castRealVec (Q.step j) :=
    Finset.sum_coe_sort T_small (fun j ↦ (ℓ j : ℝ) • Int.castRealVec (Q.step j))
  have ha_eq : Int.castRealVec a = Int.castRealVec x₀ + Int.castRealVec (a - x₀) := by
    rw [← map_add, add_sub_cancel]
  dsimp only [s, w]
  rw [hsmall_eq, add_assoc, ← hsplit, ← hcast_eval, ← ha_eq]

end FreimanBiluTheorem

end PaperLib.Int
