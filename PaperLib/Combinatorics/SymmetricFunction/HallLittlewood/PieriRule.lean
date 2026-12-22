/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.KostkaFoulkes

/-!
# Macdonald's $e_r$-Pieri Rule for Hall–Littlewood Polynomials

Establishes Macdonald's vertical-strip $e_r$-Pieri rule (`TauCeti.esymm_mul_hallLittlewoodP`)
over any commutative ring $R$ and parameter $t \in R$:
$$e_r(X_n) \cdot P_\nu(X_n; t) = \sum_{\substack{\mu \vdash |\nu| + r \\ \mu / \nu \text{ vert}}}
\psi'_{\mu/\nu}(t) \cdot P_\mu(X_n; t).$$

## Main declarations

- `TauCeti.esymm_mul_hallLittlewoodP`: Macdonald's vertical-strip $e_r$-Pieri rule for
  Hall–Littlewood polynomials $P_\nu(X_n; t)$.
-/

public section

open MvPolynomial Finset Equiv
open scoped Polynomial

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition ofRowLensFin rowLen_ofRowLensFin card_ofRowLensFin)

/-! ### Macdonald's $e_r$-Pieri rule for Hall–Littlewood polynomials -/

section PieriRule

private theorem esymm_eq_sum_piAntidiag_blocks {R : Type*} [CommRing R] {n M : ℕ}
    (B : Fin M → Finset (Fin n)) (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂))
    (hcov : ∀ i : Fin n, ∃ k : Fin M, i ∈ B k) (r : ℕ) :
    esymm (Fin n) R r = ∑ a ∈ Finset.piAntidiag (univ : Finset (Fin M)) r,
      ∏ k : Fin M, setEsymm (B k) (a k) := by
  classical
  have hprod (a : Fin M → ℕ) : ∏ k : Fin M, setEsymm (B k) (a k) =
      ∑ f ∈ Fintype.piFinset (fun k : Fin M ↦ (B k).powersetCard (a k)),
        ∏ k : Fin M, ∏ i ∈ f k, (X i : MvPolynomial (Fin n) R) := by
    simp only [setEsymm_def, prod_univ_sum]
  simp_rw [hprod]; rw [esymm, sum_sigma']
  refine (sum_bij (fun p _ ↦ univ.biUnion p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun T hT ↦ ?_) (fun p hp ↦ ?_)).symm
  · rcases mem_sigma.mp hp with ⟨ha, hf⟩
    have hf' (k) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hf k)
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_biUnion fun _ _ _ _ hne ↦ (hdisj hne).mono (hf' _).1 (hf' _).1]
    exact (sum_congr rfl fun k _ ↦ (hf' k).2).trans (Finset.mem_piAntidiag.mp ha).1
  · rcases mem_sigma.mp hp₁ with ⟨_, hf₁⟩; rcases mem_sigma.mp hp₂ with ⟨_, hf₂⟩
    have hf₁' (k) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hf₁ k)
    have hf₂' (k) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hf₂ k)
    have h2 : p₁.2 = p₂.2 := funext fun k ↦ ext fun i ↦ by
      have hiff (f : Fin M → Finset (Fin n)) (hf : ∀ m, f m ⊆ B m) :
          i ∈ f k ↔ i ∈ univ.biUnion f ∧ i ∈ B k :=
        ⟨fun hi ↦ ⟨mem_biUnion.mpr ⟨k, mem_univ _, hi⟩, hf k hi⟩, fun ⟨hu, hb⟩ ↦ by
          rcases mem_biUnion.mp hu with ⟨m, _, hm⟩
          exact if hmk : m = k then hmk ▸ hm
            else absurd (hf m hm) (disjoint_right.mp (hdisj hmk) hb)⟩
      rw [hiff _ (fun m ↦ (hf₁' m).1), hiff _ (fun m ↦ (hf₂' m).1), h]
    exact Sigma.ext (funext fun k ↦ by rw [← (hf₁' k).2, ← (hf₂' k).2, h2]) (heq_of_eq h2)
  · let f : Fin M → Finset (Fin n) := fun k ↦ T ∩ B k
    have hbu : univ.biUnion f = T := ext fun i ↦ by
      simp only [mem_biUnion, mem_univ, true_and, f, mem_inter]
      exact ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hi ↦ let ⟨k, hk⟩ := hcov i; ⟨k, hi, hk⟩⟩
    have hcard : ∑ k : Fin M, (f k).card = r := by
      rw [← card_biUnion (fun _ _ _ _ hne ↦ (hdisj hne).mono inter_subset_right
        inter_subset_right), hbu, (mem_powersetCard.mp hT).2]
    exact ⟨⟨fun k ↦ (f k).card, f⟩, mem_sigma.mpr ⟨Finset.mem_piAntidiag.mpr ⟨hcard,
      fun _ _ ↦ mem_univ _⟩, Fintype.mem_piFinset.mpr fun k ↦
      mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩⟩, hbu⟩
  · rcases mem_sigma.mp hp with ⟨_, hf⟩
    exact (prod_biUnion fun _ _ _ _ hne ↦ (hdisj hne).mono
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp hf _)).1
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp hf _)).1).symm

private theorem colLen_interlace_of_isVerticalStrip {μ ν : YoungDiagram} (hvs : μ.IsVerticalStrip ν)
    (c : ℕ) : μ.colLen (c + 1) ≤ ν.colLen c ∧ ν.colLen c ≤ μ.colLen c := by
  simpa only [YoungDiagram.rowLen_transpose] using YoungDiagram.interlacedBy_iff.mp
    (YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvs) c

private theorem hlMultiplicity_pieri_identity {R : Type*} [CommRing R] {n : ℕ}
    {ν μ : YoungDiagram} (hμn : μ.colLen 0 ≤ n) (hvs : μ.IsVerticalStrip ν) (t : R) {M : ℕ}
    (hM : μ.rowLen 0 + 1 ≤ M) :
    hlMultiplicity R n ν t * hlPieriCoeff μ ν t = hlMultiplicity R n μ t *
      ∏ k : Fin M, QAnalogue.qBinom t (hlPartMult n ν k) (μ.colLen k - ν.colLen k) := by
  let qF := QAnalogue.qFactorial (Polynomial.X : ℤ[X])
  let qB := QAnalogue.qBinom (Polynomial.X : ℤ[X])
  suffices huniv : hlMultiplicity ℤ[X] n ν Polynomial.X * hlPieriCoeff μ ν Polynomial.X =
      hlMultiplicity ℤ[X] n μ Polynomial.X *
        ∏ k : Fin M, qB (hlPartMult n ν k) (μ.colLen k - ν.colLen k) by
    simpa only [map_mul, map_prod, map_hlMultiplicity, map_hlPieriCoeff, QAnalogue.map_qBinom,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, qB] using
      congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) t) huniv
  have hνμ : ν ≤ μ := hvs.le
  have hνn : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hνμ 0).trans hμn
  have hint := colLen_interlace_of_isVerticalStrip hvs
  let top (D : YoungDiagram) (k : ℕ) : ℕ := if k = 0 then n else D.colLen (k - 1)
  have hle_b (k : ℕ) : μ.colLen k - ν.colLen k ≤ hlPartMult n ν k := by
    rw [hlPartMult_eq_sub_colLen hνn k]; cases k with
    | zero => simp only [↓reduceIte]; have := (hint 0).2; omega
    | succ c => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]; have := (hint c).1; have := (hint (c + 1)).2; omega
  have hsub_b (k : ℕ) : hlPartMult n ν k - (μ.colLen k - ν.colLen k) = top ν k - μ.colLen k := by
    rw [hlPartMult_eq_sub_colLen hνn k]; dsimp [top]; have := (hint k).2; cases k with
    | zero => simp only [↓reduceIte]; omega
    | succ c => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]; have := (hint c).1; omega
  have hle_p (k : ℕ) : μ.colLen k - ν.colLen k ≤ μ.colLen k - μ.colLen (k + 1) := by
    have := (hint k).1; have := (hint k).2; omega
  have hsub_p (k : ℕ) : (μ.colLen k - μ.colLen (k + 1)) - (μ.colLen k - ν.colLen k) =
      ν.colLen k - μ.colLen (k + 1) := by have := (hint k).1; have := (hint k).2; omega
  have hqF_ne (k : ℕ) : qF k ≠ 0 := by
    simpa only [qF, QAnalogue.polyQFactorial_def] using
      (QAnalogue.monic_polyQFactorial (R := ℤ) k).ne_zero
  let D : ℤ[X] := qF (n - μ.colLen 0) *
    ∏ k ∈ range M, (qF (μ.colLen k - ν.colLen k) * qF (ν.colLen k - μ.colLen (k + 1)))
  refine mul_right_cancel₀ (b := D) (mul_ne_zero (hqF_ne _)
    (prod_ne_zero_iff.mpr fun _ _ ↦ mul_ne_zero (hqF_ne _) (hqF_ne _))) ?_
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hμM' : μ.colLen M' = 0 := colLen_eq_zero_of_rowLen_le (by omega)
  have hμM'1 : μ.colLen (M' + 1) = 0 := colLen_eq_zero_of_rowLen_le (by omega)
  have hνM' : ν.colLen M' = 0 :=
    Nat.eq_zero_of_le_zero ((YoungDiagram.colLen_le_of_le hνμ M').trans hμM'.le)
  have hshift_μ : qF (n - μ.colLen 0) * ∏ k ∈ range (M' + 1), qF (μ.colLen k - μ.colLen (k + 1)) =
      ∏ k ∈ range (M' + 1), qF (hlPartMult n μ k) := by
    rw [prod_range_succ (fun k ↦ qF (μ.colLen k - μ.colLen (k + 1))), hμM', hμM'1, Nat.sub_zero,
      show qF 0 = 1 from QAnalogue.qFactorial_zero _, mul_one,
      prod_range_succ' (fun k ↦ qF (hlPartMult n μ k)), hlPartMult_eq_sub_colLen hμn 0, mul_comm]
    simp only [↓reduceIte]
    exact congrArg (· * _) (prod_congr rfl fun k _ ↦ by
      rw [hlPartMult_eq_sub_colLen hμn (k + 1)]; simp)
  have hshift_top : qF (n - μ.colLen 0) * ∏ k ∈ range (M' + 1), qF (ν.colLen k - μ.colLen (k + 1)) =
      ∏ k ∈ range (M' + 1), qF (top ν k - μ.colLen k) := by
    rw [prod_range_succ (fun k ↦ qF (ν.colLen k - μ.colLen (k + 1))), hνM', hμM'1, Nat.sub_zero,
      show qF 0 = 1 from QAnalogue.qFactorial_zero _, mul_one,
      prod_range_succ' (fun k ↦ qF (top ν k - μ.colLen k)), mul_comm]
    simp only [top, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  have hL : hlMultiplicity ℤ[X] n ν Polynomial.X * hlPieriCoeff μ ν Polynomial.X * D =
      (∏ k ∈ range (M' + 1), qF (hlPartMult n ν k)) *
        (∏ k ∈ range (M' + 1), qF (hlPartMult n μ k)) := by
    rw [hlMultiplicity_eq_prod_range n ν Polynomial.X (M := M' + 1)
        (by have := YoungDiagram.rowLen_le_of_le hνμ 0; omega),
      hlPieriCoeff_eq_prod_range hνμ Polynomial.X (M := M' + 1) (by omega), ← hshift_μ]
    have hp : (∏ k ∈ range (M' + 1), qB (μ.colLen k - μ.colLen (k + 1)) (μ.colLen k - ν.colLen k)) *
        (∏ k ∈ range (M' + 1),
          (qF (μ.colLen k - ν.colLen k) * qF (ν.colLen k - μ.colLen (k + 1)))) =
        ∏ k ∈ range (M' + 1), qF (μ.colLen k - μ.colLen (k + 1)) := by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun k _ ↦ ?_
      have hq := QAnalogue.qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) (hle_p k)
      rw [hsub_p k] at hq; dsimp [qB, qF]; linear_combination hq
    dsimp only [D, qF, qB] at hp ⊢
    linear_combination (∏ k ∈ range (M' + 1), qF (hlPartMult n ν k)) * qF (n - μ.colLen 0) * hp
  have hR : hlMultiplicity ℤ[X] n μ Polynomial.X * (∏ k : Fin (M' + 1),
        qB (hlPartMult n ν k) (μ.colLen k - ν.colLen k)) * D =
      (∏ k ∈ range (M' + 1), qF (hlPartMult n μ k)) *
        (∏ k ∈ range (M' + 1), qF (hlPartMult n ν k)) := by
    rw [hlMultiplicity_eq_prod_range n μ Polynomial.X (M := M' + 1) (by omega),
      Fin.prod_univ_eq_prod_range
        (fun k ↦ qB (hlPartMult n ν k) (μ.colLen k - ν.colLen k)) (M' + 1)]
    have hb : (∏ k ∈ range (M' + 1), qB (hlPartMult n ν k) (μ.colLen k - ν.colLen k)) *
        (∏ k ∈ range (M' + 1), qF (μ.colLen k - ν.colLen k)) *
        (∏ k ∈ range (M' + 1), qF (top ν k - μ.colLen k)) =
        ∏ k ∈ range (M' + 1), qF (hlPartMult n ν k) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]; refine prod_congr rfl fun k _ ↦ ?_
      have hq := QAnalogue.qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) (hle_b k)
      rw [hsub_b k] at hq; dsimp [qB, qF]; linear_combination hq
    dsimp only [D]; rw [prod_mul_distrib]
    have h1 := congrArg ((∏ k ∈ range (M' + 1), qF (hlPartMult n μ k)) * ·) hb
    rw [← hshift_top] at h1; dsimp only [qF, qB] at h1 ⊢; linear_combination h1
  rw [hL, hR, mul_comm]

/-- **Macdonald's $e_r$-Pieri rule for Hall–Littlewood polynomials**:
$$e_r(X_n) \cdot P_\nu(X_n; t) = \sum_{\substack{\mu \vdash |\nu| + r \\ \mu / \nu \text{ vert}}}
\psi'_{\mu/\nu}(t) \cdot P_\mu(X_n; t).$$ -/
theorem esymm_mul_hallLittlewoodP (R : Type*) [CommRing R] (n : ℕ) (ν : YoungDiagram) (r : ℕ)
    (t : R) [DecidablePred fun μ : (ν.card + r).Partition ↦ (ofPartition μ).IsVerticalStrip ν] :
    esymm (Fin n) R r * hallLittlewoodP R n ν t =
      ∑ μ : (ν.card + r).Partition with (ofPartition μ).IsVerticalStrip ν,
        hlPieriCoeff (ofPartition μ) ν t • hallLittlewoodP R n (ofPartition μ) t := by
  classical
  let tx : ℤ[X] := Polynomial.X
  suffices huniv : esymm (Fin n) ℤ[X] r * hallLittlewoodP ℤ[X] n ν tx =
      ∑ μ : (ν.card + r).Partition with (ofPartition μ).IsVerticalStrip ν,
        hlPieriCoeff (ofPartition μ) ν tx • hallLittlewoodP ℤ[X] n (ofPartition μ) tx by
    have h := congrArg (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)) huniv
    simp only [map_mul, map_esymm, map_hallLittlewoodP, map_sum, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, tx] at h
    refine h.trans (sum_congr rfl fun μ _ ↦ ?_)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, map_C, map_hallLittlewoodP, map_hlPieriCoeff,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  by_cases hνn : ν.colLen 0 ≤ n
  · let M : ℕ := ν.rowLen 0 + 2
    let blkL (k : Fin M) : ℕ := ν.colLen k
    let blkR (k : Fin M) : ℕ := if (k : ℕ) = 0 then n else ν.colLen ((k : ℕ) - 1)
    let B (k : Fin M) : Finset (Fin n) := intSet n (blkL k) (blkR k)
    let xν : MvPolynomial (Fin n) ℤ[X] := ∏ i : Fin n, X i ^ ν.rowLen i
    let alt : MvPolynomial (Fin n) ℤ[X] := alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ))
    let ker : MvPolynomial (Fin n) ℤ[X] := hlKernel n tx
    let qB := QAnalogue.qBinom tx
    have hB_eq (k : Fin M) : B k = univ.filter (fun i : Fin n ↦ ν.rowLen i = k) :=
      (filter_rowLen_eq_intSet ν k).symm
    have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) := fun k₁ k₂ hne ↦ by
      dsimp only; rw [hB_eq, hB_eq, disjoint_left]; intro i h1 h2
      exact hne (Fin.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hB_cov (i : Fin n) : ∃ k : Fin M, i ∈ B k :=
      ⟨⟨ν.rowLen i, (ν.rowLen_anti 0 i (Nat.zero_le _)).trans_lt (by omega)⟩, by rw [hB_eq]; simp⟩
    have hLR (k : Fin M) : blkL k ≤ blkR k ∧ blkR k ≤ n := by
      dsimp [blkL, blkR]; cases hk : (k : ℕ) with
      | zero => simp [hνn]
      | succ c => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]; exact ⟨ν.colLen_anti c (c + 1) (Nat.le_succ c),
          (ν.colLen_anti 0 c (Nat.zero_le c)).trans hνn⟩
    refine mul_left_cancel₀ (a := C (hlMultiplicity ℤ[X] n ν tx) * alt) (mul_ne_zero (fun h ↦ by
      have hc := MvPolynomial.C_injective (Fin n) ℤ[X] (h.trans (map_zero _).symm)
      rw [hlMultiplicity_eq_prod_range n ν tx (M := M) (by omega)] at hc
      exact prod_ne_zero_iff.mpr (fun k _ ↦ by
        simpa only [tx, QAnalogue.polyQFactorial_def] using
          (QAnalogue.monic_polyQFactorial (R := ℤ) (hlPartMult n ν k)).ne_zero) hc)
      (alternant_ne_zero_of_injective (injective_staircase n))) ?_
    have hlhs : C (hlMultiplicity ℤ[X] n ν tx) * alt *
          (esymm (Fin n) ℤ[X] r * hallLittlewoodP ℤ[X] n ν tx) =
        ∑ a ∈ Finset.piAntidiag (univ : Finset (Fin M)) r,
          skewSymmetrize (xν * (∏ k : Fin M, setEsymm (B k) (a k)) * ker) := by
      have hss (s : Finset (Fin M → ℕ)) (f : (Fin M → ℕ) → MvPolynomial (Fin n) ℤ[X]) :
          skewSymmetrize (∑ x ∈ s, f x) = ∑ x ∈ s, skewSymmetrize (f x) := by
        simp only [skewSymmetrize_def, map_sum, smul_sum]; exact sum_comm
      rw [show C (hlMultiplicity ℤ[X] n ν tx) * alt *
          (esymm (Fin n) ℤ[X] r * hallLittlewoodP ℤ[X] n ν tx) =
          esymm (Fin n) ℤ[X] r * (C (hlMultiplicity ℤ[X] n ν tx) * alt *
            hallLittlewoodP ℤ[X] n ν tx) by ring,
        hlMultiplicity_mul_alternant_mul_hallLittlewoodP (R := ℤ[X]) (n := n) hνn tx,
        hlSymmetrizer_def, skewSymmetrize_def, mul_sum,
        show (∑ σ : Perm (Fin n), esymm (Fin n) ℤ[X] r * (Perm.sign σ • rename σ (xν * ker))) =
          skewSymmetrize (esymm (Fin n) ℤ[X] r * (xν * ker)) from by
          rw [skewSymmetrize_def]; refine sum_congr rfl fun σ _ ↦ ?_
          rw [map_mul (rename σ) (esymm (Fin n) ℤ[X] r), esymm_isSymmetric (Fin n) ℤ[X] r σ,
            mul_smul_comm],
        show esymm (Fin n) ℤ[X] r * (xν * ker) = xν * esymm (Fin n) ℤ[X] r * ker by ring,
        esymm_eq_sum_piAntidiag_blocks B hB_disj hB_cov r, mul_sum, sum_mul, hss]
    have hstep (a : Fin M → ℕ) (ha : ∀ k : Fin M, a k ≤ blkR k - blkL k) :
        skewSymmetrize (xν * (∏ k : Fin M, setEsymm (B k) (a k)) * ker) =
          C (∏ k : Fin M, qB (hlPartMult n ν k) (a k)) *
            skewSymmetrize (xν * (∏ k : Fin M, intTopProd n (blkL k) (a k)) * ker) := by
      have hind (m : ℕ) (hm : m ≤ M) :
          skewSymmetrize (xν * (∏ k : Fin M, if (k : ℕ) < m then intTopProd n (blkL k) (a k)
              else setEsymm (B k) (a k)) * ker) *
            C (∏ k : Fin M, if (k : ℕ) < m then qB (blkR k - blkL k) (a k) else 1) =
          skewSymmetrize (xν * (∏ k : Fin M, setEsymm (B k) (a k)) * ker) := by
        induction m with
        | zero => simp
        | succ m ih =>
          let k₀ : Fin M := ⟨m, hm⟩
          let A : MvPolynomial (Fin n) ℤ[X] := xν * ∏ k ∈ univ.erase k₀,
            if (k : ℕ) < m then intTopProd n (blkL k) (a k) else setEsymm (B k) (a k)
          have hA_inv (u : fixOutside (B k₀)) : rename u.val A = A := by
            dsimp only [A, xν]; rw [map_mul, map_prod, map_prod]; congr 1
            · refine prod_bij (fun i _ ↦ u.val i) (fun _ _ ↦ mem_univ _)
                (fun _ _ _ _ h ↦ u.val.injective h) (fun j _ ↦ ⟨u.val⁻¹ j, mem_univ _, by simp⟩)
                fun i _ ↦ ?_
              rw [map_pow, rename_X]
              by_cases hi : i ∈ B k₀
              · have h1 := (mem_filter.mp ((Finset.ext_iff.mp (hB_eq k₀) i).mp hi)).2
                have h2 := (mem_filter.mp
                  ((Finset.ext_iff.mp (hB_eq k₀) (u.val i)).mp (mem_of_fixOutside (u := u) hi))).2
                rw [h1, h2]
              · rw [u.property i hi]
            · refine prod_congr rfl fun k hk ↦ ?_
              have hfix (i : Fin n) (hi : i ∈ B k) : u.val i = i :=
                u.property i (disjoint_left.mp (hB_disj (mem_erase.mp hk).1) hi)
              split_ifs
              · rw [intTopProd_def, map_prod]; exact prod_congr rfl fun i hi ↦ by
                  rw [rename_X, hfix i (mem_intSet.mpr (by
                    have := mem_intSet.mp hi; have := ha k; omega))]
              · rw [setEsymm_def, map_sum]; exact sum_congr rfl fun T hT ↦ by
                  rw [map_prod]; exact prod_congr rfl fun i hi ↦ by
                    rw [rename_X, hfix i ((mem_powersetCard.mp hT).1 hi)]
          have hlt_eq {k : Fin M} (hk : k ∈ univ.erase k₀) : ((k : ℕ) < m + 1) ↔ ((k : ℕ) < m) := by
            have : (k : ℕ) ≠ m := fun h ↦ (mem_erase.mp hk).1 (Fin.ext h); omega
          have hprod_m : xν * (∏ k : Fin M, if (k : ℕ) < m then intTopProd n (blkL k) (a k)
              else setEsymm (B k) (a k)) = A * setEsymm (B k₀) (a k₀) := by
            rw [← mul_prod_erase univ _ (mem_univ k₀), ite_eq_right (Nat.lt_irrefl m)]
            dsimp [A]; ring
          have hprod_m1 : xν * (∏ k : Fin M, if (k : ℕ) < m + 1 then intTopProd n (blkL k) (a k)
              else setEsymm (B k) (a k)) = A * intTopProd n (blkL k₀) (a k₀) := by
            rw [← mul_prod_erase univ _ (mem_univ k₀), ite_eq_left (Nat.lt_succ_self m),
              prod_congr rfl (g := fun k : Fin M ↦ if (k : ℕ) < m then
                intTopProd (R := ℤ[X]) n (blkL k) (a k) else setEsymm (B k) (a k))
                fun k hk ↦ by simp only [hlt_eq hk]]; dsimp [A]; ring
          have hcoeff : (∏ k : Fin M, if (k : ℕ) < m + 1 then qB (blkR k - blkL k) (a k) else 1) =
              qB (blkR k₀ - blkL k₀) (a k₀) *
                ∏ k : Fin M, if (k : ℕ) < m then qB (blkR k - blkL k) (a k) else 1 := by
            rw [← mul_prod_erase univ _ (mem_univ k₀), ite_eq_left (Nat.lt_succ_self m),
              ← mul_prod_erase univ (fun k : Fin M ↦ if (k : ℕ) < m then
                qB (blkR k - blkL k) (a k) else 1) (mem_univ k₀),
              ite_eq_right (Nat.lt_irrefl m), one_mul]
            exact congrArg _ (prod_congr rfl fun k hk ↦ by simp only [hlt_eq hk])
          rw [hprod_m1, hcoeff, map_mul, ← ih (Nat.le_of_succ_le hm), hprod_m,
            skewSymmetrize_intSet_esymm_replace (hLR k₀).1 (hLR k₀).2 (ha k₀) tx A hA_inv]; ring
      have hM_end := (hind M le_rfl).symm; simp only [Fin.is_lt, ↓reduceIte] at hM_end
      rw [hM_end, mul_comm]; refine congrArg (· * _) (congrArg C (prod_congr rfl fun k _ ↦ ?_))
      rw [hlPartMult_def, ← hB_eq k, card_intSet (hLR k).1 (hLR k).2]
    have hnot0 : ∑ a ∈ (Finset.piAntidiag (univ : Finset (Fin M)) r).filter
        (fun a ↦ ¬∀ k : Fin M, a k ≤ blkR k - blkL k),
        skewSymmetrize (xν * (∏ k : Fin M, setEsymm (B k) (a k)) * ker) = 0 :=
      sum_eq_zero fun a ha ↦ by
        have hnot := (mem_filter.mp ha).2; push Not at hnot; rcases hnot with ⟨k, hk⟩
        rw [prod_eq_zero (mem_univ k) (by rw [setEsymm_def, powersetCard_eq_empty.mpr
          (by rw [card_intSet (hLR k).1 (hLR k).2]; exact hk), sum_empty]),
          mul_zero, zero_mul, skewSymmetrize_def]; simp
    rw [hlhs, mul_sum, ← sum_filter_add_sum_filter_not _
        (fun a ↦ ∀ k : Fin M, a k ≤ blkR k - blkL k), hnot0, add_zero,
      sum_congr rfl fun a ha ↦ hstep a (mem_filter.mp ha).2]
    let topSet (a : Fin M → ℕ) : Finset (Fin n) :=
      univ.biUnion fun k : Fin M ↦ intSet n (blkL k) (blkL k + a k)
    have hdisj_top (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) : Pairwise fun k₁ k₂ ↦
        Disjoint (intSet n (blkL k₁) (blkL k₁ + a k₁)) (intSet n (blkL k₂) (blkL k₂ + a k₂)) :=
      fun k₁ k₂ hne ↦ (hB_disj hne).mono
        (fun _ hi ↦ mem_intSet.mpr (by have := mem_intSet.mp hi; have := ha k₁; omega))
        (fun _ hi ↦ mem_intSet.mpr (by have := mem_intSet.mp hi; have := ha k₂; omega))
    have htop_prod (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) :
        xν * (∏ k : Fin M, intTopProd n (blkL k) (a k)) =
        ∏ i : Fin n, X i ^ (ν.rowLen i + if i ∈ topSet a then 1 else 0) := by
      have hp1 : ∏ k : Fin M, intTopProd (R := ℤ[X]) n (blkL k) (a k) =
          ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ[X]) ^ (if i ∈ topSet a then 1 else 0) := by
        have h1 : ∏ i ∈ univ.filter (fun i : Fin n ↦ i ∉ topSet a),
            (X i : MvPolynomial (Fin n) ℤ[X]) ^ (if i ∈ topSet a then 1 else 0) = 1 :=
          prod_eq_one fun _ hi ↦ by rw [ite_eq_right (mem_filter.mp hi).2, pow_zero]
        simp only [intTopProd_def]; rw [← prod_biUnion (fun _ _ _ _ hne ↦ hdisj_top a ha hne),
          ← prod_filter_mul_prod_filter_not univ (fun i : Fin n ↦ i ∈ topSet a), h1, mul_one]
        exact prod_congr (by ext i; simp [topSet]) fun _ hi ↦ by
          rw [ite_eq_left (mem_filter.mp hi).2, pow_one]
      rw [hp1, ← prod_mul_distrib]; exact prod_congr rfl fun _ _ ↦ (pow_add _ _ _).symm
    have hgt_iff (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) (k : Fin M) (i : Fin n) :
        (k : ℕ) < ν.rowLen i + (if i ∈ topSet a then 1 else 0) ↔ (i : ℕ) < ν.colLen k + a k := by
      let m₀ : Fin M := ⟨ν.rowLen i, (ν.rowLen_anti 0 i (Nat.zero_le _)).trans_lt (by omega)⟩
      have hi_in_m₀ : i ∈ B m₀ := by rw [hB_eq]; simp [m₀]
      have hi_top_iff : i ∈ topSet a ↔ (i : ℕ) < blkL m₀ + a m₀ := by
        simp only [topSet, mem_biUnion, mem_univ, true_and, mem_intSet]
        refine ⟨fun ⟨m, hm1, hm2⟩ ↦ ?_, fun h ↦ ⟨m₀, (mem_intSet.mp hi_in_m₀).1, h⟩⟩
        have hm_eq : m = m₀ := by
          by_contra hne
          exact disjoint_left.mp (hB_disj hne)
            (mem_intSet.mpr ⟨hm1, by have := ha m; omega⟩) hi_in_m₀
        exact hm_eq ▸ hm2
      by_cases hlt : (k : ℕ) < ν.rowLen i
      · have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      · by_cases heq : (k : ℕ) = ν.rowLen i
        · have hkm : k = m₀ := Fin.ext heq; subst hkm; split_ifs with hmem
          · exact ⟨fun _ ↦ hi_top_iff.mp hmem, fun _ ↦ by dsimp [m₀]; omega⟩
          · exact ⟨fun h ↦ by dsimp [m₀] at h; omega, fun h ↦ absurd (hi_top_iff.mpr h) hmem⟩
        · have h2 : ¬ ((i : ℕ) < ν.colLen k + a k) := by
            have hle1 : blkL k + a k ≤ blkR k := by have := ha k; have := (hLR k).1; omega
            have hle2 : blkR k ≤ (i : ℕ) := by
              rw [show blkR k = ν.colLen ((k : ℕ) - 1) from by
                dsimp [blkR]; rw [ite_eq_right (by omega)]]
              by_contra hlti
              have := YoungDiagram.mem_iff_lt_rowLen.mp
                (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlti)); omega
            dsimp [blkL] at hle1; omega
          split_ifs <;> omega
    have hanti (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) :
        Antitone (fun i : Fin n ↦ ν.rowLen i + if i ∈ topSet a then 1 else 0) := fun i j hij ↦ by
      by_contra hlt; push Not at hlt
      let k : Fin M := ⟨ν.rowLen i + (if i ∈ topSet a then 1 else 0), by
        have := ν.rowLen_anti 0 i (Nat.zero_le _); split_ifs <;> omega⟩
      have h1 := (hgt_iff a ha k j).mp hlt; have h2 := mt (hgt_iff a ha k i).mpr (Nat.lt_irrefl _)
      have := Fin.le_def.mp hij; omega
    let diagOf (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) : YoungDiagram :=
      ofRowLensFin (fun i : Fin n ↦ ν.rowLen i + if i ∈ topSet a then 1 else 0) (hanti a ha)
    have hdiag_colLen (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) (k : Fin M) :
        (diagOf a ha).colLen k = ν.colLen k + a k := by
      have hle : ν.colLen k + a k ≤ n := by
        have := ha k; have := (hLR k).1; have := (hLR k).2; dsimp [blkL] at *; omega
      refine le_antisymm ?_ ?_
      · by_contra hlt; push Not at hlt
        have hlt_n : ν.colLen k + a k < n := by
          have := (diagOf a ha).colLen_anti 0 k (Nat.zero_le _)
          have : (diagOf a ha).colLen 0 ≤ n :=
            YoungDiagram.colLen_zero_ofRowLensFin_le _ (hanti a ha)
          omega
        have hm := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
        rw [rowLen_ofRowLensFin _ (hanti a ha) ⟨ν.colLen k + a k, hlt_n⟩] at hm
        exact Nat.lt_irrefl _ ((hgt_iff a ha k ⟨ν.colLen k + a k, hlt_n⟩).mp hm)
      · by_contra hlt; push Not at hlt
        have hm : (k : ℕ) < (diagOf a ha).rowLen ((diagOf a ha).colLen k) := by
          rw [rowLen_ofRowLensFin _ (hanti a ha) ⟨(diagOf a ha).colLen k, by omega⟩]
          exact (hgt_iff a ha k ⟨(diagOf a ha).colLen k, by omega⟩).mpr hlt
        exact Nat.lt_irrefl _
          (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hm))
    have hdiag_card (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) (hsum : ∑ k, a k = r) :
        (diagOf a ha).card = ν.card + r := by
      have hcard_top : (topSet a).card = r := by
        rw [card_biUnion fun _ _ _ _ hne ↦ hdisj_top a ha hne]
        exact (sum_congr rfl fun k _ ↦ (card_intSet (Nat.le_add_right _ _)
          (by have := ha k; have := (hLR k).1; have := (hLR k).2; omega)).trans
            (Nat.add_sub_cancel_left _ _)).trans hsum
      simpa only [hcard_top] using YoungDiagram.card_ofRowLensFin_add_ite (hanti a ha) hνn
    have hdiag_row0 (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) :
        (diagOf a ha).rowLen 0 + 1 ≤ M := by
      cases n with
      | zero => rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (hanti a ha) le_rfl]; omega
      | succ n' =>
        rw [rowLen_ofRowLensFin _ (hanti a ha) ⟨0, Nat.succ_pos _⟩]; dsimp only; split_ifs <;> omega
    have hcast_of (D : YoungDiagram) (hD : D.card = ν.card + r) :
        ofPartition (cast (congrArg Nat.Partition hD) (shapePartition D)) = D := by
      generalize h : ν.card + r = d at hD ⊢; subst hD; exact ofPartition_shapePartition _
    have hval_eq (a : Fin M → ℕ) (ha : ∀ k, a k ≤ blkR k - blkL k) :
        C (∏ k : Fin M, qB (hlPartMult n ν k) (a k)) *
            skewSymmetrize (xν * (∏ k : Fin M, intTopProd n (blkL k) (a k)) * ker) =
          C (hlMultiplicity ℤ[X] n ν tx) * alt *
            (hlPieriCoeff (diagOf a ha) ν tx • hallLittlewoodP ℤ[X] n (diagOf a ha) tx) := by
      rw [htop_prod a ha, show (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ[X]) ^
            (ν.rowLen i + if i ∈ topSet a then 1 else 0)) =
          ∏ i : Fin n, X i ^ (diagOf a ha).rowLen i from prod_congr rfl fun i _ ↦ by
            dsimp only [diagOf]; rw [rowLen_ofRowLensFin], ← hlSymmetrizer_def,
        ← hlMultiplicity_mul_alternant_mul_hallLittlewoodP (R := ℤ[X]) (n := n)
          (YoungDiagram.colLen_zero_ofRowLensFin_le _ (hanti a ha)) tx,
        Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have hid := congrArg (C : ℤ[X] → MvPolynomial (Fin n) ℤ[X])
        (hlMultiplicity_pieri_identity (R := ℤ[X])
          (YoungDiagram.colLen_zero_ofRowLensFin_le _ (hanti a ha))
          (YoungDiagram.isVerticalStrip_ofRowLensFin (hanti a ha) hνn) tx (hdiag_row0 a ha))
      simp only [map_mul] at hid
      rw [show (∏ k : Fin M, QAnalogue.qBinom tx (hlPartMult n ν k)
            ((diagOf a ha).colLen k - ν.colLen k)) =
          ∏ k : Fin M, qB (hlPartMult n ν k) (a k) from
        prod_congr rfl fun k _ ↦ by rw [hdiag_colLen a ha k, Nat.add_sub_cancel_left]] at hid
      linear_combination -alt * hallLittlewoodP ℤ[X] n (diagOf a ha) tx * hid
    let toPart (a : Fin M → ℕ) (ha : a ∈ (Finset.piAntidiag (univ : Finset (Fin M)) r).filter
        fun a ↦ ∀ k : Fin M, a k ≤ blkR k - blkL k) : (ν.card + r).Partition :=
      cast (congrArg Nat.Partition (hdiag_card a (mem_filter.mp ha).2
        (Finset.mem_piAntidiag.mp (mem_filter.mp ha).1).1))
        (shapePartition (diagOf a (mem_filter.mp ha).2))
    have htoPart_of (a ha) : ofPartition (toPart a ha) = diagOf a (mem_filter.mp ha).2 :=
      hcast_of _ (hdiag_card a (mem_filter.mp ha).2
        (Finset.mem_piAntidiag.mp (mem_filter.mp ha).1).1)
    refine sum_bij_ne_zero (fun a ha _ ↦ toPart a ha)
      (fun a ha _ ↦ mem_filter.mpr ⟨mem_univ _, (htoPart_of a ha).symm ▸
        YoungDiagram.isVerticalStrip_ofRowLensFin (hanti a (mem_filter.mp ha).2) hνn⟩)
      (fun a₁ ha₁ _ a₂ ha₂ _ h ↦ funext fun k ↦ Nat.add_left_cancel
        ((hdiag_colLen a₁ (mem_filter.mp ha₁).2 k).symm.trans
          ((congrArg (fun D : YoungDiagram ↦ D.colLen k)
            (by rw [← htoPart_of a₁ ha₁, ← htoPart_of a₂ ha₂, h])).trans
            (hdiag_colLen a₂ (mem_filter.mp ha₂).2 k))))
      (fun μ hμ hne ↦ ?_) (fun a ha _ ↦ by rw [htoPart_of a ha, hval_eq a (mem_filter.mp ha).2])
    · have hμn : (ofPartition μ).colLen 0 ≤ n := by
        by_contra hlt; apply hne
        rw [hallLittlewoodP_eq_zero_of_lt_colLen ℤ[X] (not_le.mp hlt), smul_zero, mul_zero]
      have hvs := (mem_filter.mp hμ).2; have hint := colLen_interlace_of_isVerticalStrip hvs
      have hμ_row0 : (ofPartition μ).rowLen 0 + 1 ≤ M := by have := hvs.rowLen_le_succ 0; omega
      let a : Fin M → ℕ := fun k ↦ (ofPartition μ).colLen k - ν.colLen k
      have ha_le (k : Fin M) : a k ≤ blkR k - blkL k := by
        dsimp [a, blkR, blkL]; cases hk : (k : ℕ) with
        | zero => simp only [↓reduceIte]; have := (hint 0).2; omega
        | succ c => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]; have := (hint c).1; have := (hint (c + 1)).2; omega
      have ha_sum : ∑ k : Fin M, a k = r := by
        have hsum_c (D : YoungDiagram) (hD : D.rowLen 0 ≤ M) :
            D.card = ∑ k : Fin M, D.colLen k := by
          rw [← YoungDiagram.card_transpose, D.transpose.card_eq_sum_range_rowLen
            (by simpa [YoungDiagram.colLen_transpose] using hD), ← Fin.sum_univ_eq_sum_range]
          exact sum_congr rfl fun k _ ↦ D.rowLen_transpose k
        have hadd : (∑ k : Fin M, a k) + (∑ k : Fin M, ν.colLen k) =
            ∑ k : Fin M, (ofPartition μ).colLen k := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hint k).2
        have h1 := hsum_c ν (by omega); have h2 := hsum_c (ofPartition μ) (by omega)
        rw [card_ofPartition] at h2; omega
      have hdiag_eq : diagOf a ha_le = ofPartition μ := by
        ext ⟨i, j⟩; change (i, j) ∈ diagOf a ha_le ↔ (i, j) ∈ ofPartition μ
        rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
        by_cases hj : j < M
        · rw [hdiag_colLen a ha_le ⟨j, hj⟩]; dsimp [a]; rw [Nat.add_sub_of_le (hint j).2]
        · rw [colLen_eq_zero_of_rowLen_le (by have := hdiag_row0 a ha_le; omega),
            colLen_eq_zero_of_rowLen_le (by omega)]
      have ha_mem : a ∈ (Finset.piAntidiag (univ : Finset (Fin M)) r).filter
          fun a ↦ ∀ k : Fin M, a k ≤ blkR k - blkL k :=
        mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨ha_sum, fun _ _ ↦ mem_univ _⟩, ha_le⟩
      exact ⟨a, ha_mem, fun h0 ↦ hne ((hval_eq a ha_le).symm.trans h0 |>.symm ▸ hdiag_eq ▸ rfl),
        YoungDiagram.ofPartition_injective ((htoPart_of a ha_mem).trans hdiag_eq)⟩
  · rw [hallLittlewoodP_eq_zero_of_lt_colLen ℤ[X] (not_le.mp hνn), mul_zero]
    symm; exact sum_eq_zero fun μ hμ ↦ by
      rw [hallLittlewoodP_eq_zero_of_lt_colLen ℤ[X]
        ((not_le.mp hνn).trans_le (YoungDiagram.colLen_le_of_le (mem_filter.mp hμ).2.le 0)),
        smul_zero]

end PieriRule

end TauCeti
