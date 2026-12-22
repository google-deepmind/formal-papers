module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Combinatorics.SimpleGraph.Cayley

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectra and Quantum Walks on Finite Abelian Cayley Graphs, Integrality, and Fractional Revival

This module develops the `spectrumMultiset` characterization of integral graphs, the exact adjacency
spectrum and continuous-time quantum walk Fourier formula for finite abelian Cayley graphs
`SimpleGraph.addCayley S`, and the general theory of fractional revival on finite simple graphs on
top of `PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer`,
`PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum`,
`PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy`,
`Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`, and
`Mathlib.Combinatorics.SimpleGraph.Cayley`.

## Main declarations

- **Spectrum multiset bridge for integral graphs**: `SimpleGraph.isIntegral_iff_spectrumMultiset`.
- **Abelian Cayley eigenvalues & spectrum**: `SimpleGraph.addCayleyAdjSet`,
  `SimpleGraph.addCayleyAdjSet_def`, `SimpleGraph.mem_addCayleyAdjSet_iff`,
  `SimpleGraph.neg_mem_addCayleyAdjSet_iff`, `SimpleGraph.zero_notMem_addCayleyAdjSet`,
  `SimpleGraph.addCayleyAdjSet_eq_of_neg_eq`, `SimpleGraph.addCayley_eq_addCayley_addCayleyAdjSet`,
  `SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet`, `SimpleGraph.addCayleyAdjEig`,
  `SimpleGraph.addCayleyAdjEig_def`, `SimpleGraph.ofReal_addCayleyAdjEig`,
  `SimpleGraph.addCayleyAdjEig_zero_char`, `SimpleGraph.addCayleyAdjEig_neg_char`,
  `SimpleGraph.sum_addCayleyAdjEig_eq_zero`, `SimpleGraph.ofReal_addCayleyAdjEig_eq_sum`,
  `SimpleGraph.ofReal_addCayleyAdjEig_finset`, `SimpleGraph.adjMatrix_addCayley_mulVec_addChar`,
  `SimpleGraph.charpoly_adjMatrix_addCayley_complex`, `SimpleGraph.charpoly_adjMatrix_addCayley`,
  `SimpleGraph.spectrumMultiset_addCayley`, `SimpleGraph.mem_spectrumMultiset_addCayley_iff`,
  `SimpleGraph.isIntegral_addCayley_iff`.
- **Abelian Cayley quantum walks & Fourier inversion**:
  `SimpleGraph.addCayley_quantumWalk_mulVec_addChar`, `SimpleGraph.addCayley_quantumWalk_apply`,
  `SimpleGraph.addCayley_quantumWalk_apply'`, `SimpleGraph.addCayley_quantumWalk_apply_zero`,
  `SimpleGraph.addCayley_quantumWalk_add`,
  `SimpleGraph.sum_addCayley_quantumWalk_mul_inv_addChar`,
  `SimpleGraph.sum_addCayley_quantumWalk_mul_addChar`.
- **Fractional revival**: `SimpleGraph.HasFractionalRevivalAt`,
  `SimpleGraph.hasFractionalRevivalAt_def`, `SimpleGraph.fractionalRevivalTimeSet`,
  `SimpleGraph.fractionalRevivalTimeSet_def`, `SimpleGraph.mem_fractionalRevivalTimeSet_iff`,
  `SimpleGraph.HasFractionalRevival`, `SimpleGraph.hasFractionalRevival_def`,
  `SimpleGraph.hasFractionalRevival_iff_nonempty_timeSet`, `SimpleGraph.HasFractionalRevivalAt.ne`,
  `SimpleGraph.HasFractionalRevivalAt.beta_ne_zero`,
  `SimpleGraph.HasFractionalRevivalAt.norm_sq_add_norm_sq`,
  `SimpleGraph.HasFractionalRevivalAt.t_ne_zero`,
  `SimpleGraph.HasFractionalRevivalAt.quantumWalk_diag_eq`,
  `SimpleGraph.HasFractionalRevivalAt.alpha_mul_star_beta_add_of_diag_eq`,
  `SimpleGraph.HasFractionalRevivalAt.addCayley_alpha_mul_star_beta_add`,
  `SimpleGraph.HasFractionalRevivalAt.neg_time`,
  `SimpleGraph.HasFractionalRevivalAt.symm_with`,
  `SimpleGraph.HasFractionalRevivalAt.addCayley_symm`, `SimpleGraph.HasFractionalRevival.symm`,
  `SimpleGraph.hasFractionalRevivalAt_iff_entries`,
  `SimpleGraph.hasFractionalRevivalAt_zero_iff_hasPerfectStateTransferAt`,
  `SimpleGraph.HasPerfectStateTransferAt.hasFractionalRevivalAt_zero`,
  `SimpleGraph.HasPerfectStateTransfer.hasFractionalRevival`,
  `SimpleGraph.hasFractionalRevival_iff_exists_real_time`,
  `SimpleGraph.Iso.hasFractionalRevivalAt_iff`, `SimpleGraph.Iso.hasFractionalRevival_iff`.
- **Concrete witnesses**: `SimpleGraph.isIntegral_pathGraph_two`,
  `SimpleGraph.hasFractionalRevivalAt_addCayley_zmodTwo`,
  `SimpleGraph.hasFractionalRevivalAt_addCayley_zmodTwo_pi_div_three`,
  `SimpleGraph.hasFractionalRevival_addCayley_zmodTwo`,
  `SimpleGraph.not_hasFractionalRevivalAt_addCayley_zmodTwo_pi`,
  `SimpleGraph.not_hasFractionalRevival_of_unique`.

## References

* Xiwang Cao, Gaojun Luo, *Fractional revival on abelian Cayley graphs*, arXiv:2208.05107 (2022)
  (source licensed under CC0 1.0).
-/

public section

open scoped Matrix Pointwise Polynomial

namespace SimpleGraph

/-! ### 1. Spectrum Multiset Characterization of Integral Simple Graphs -/

section IntegralGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Characterization of `SimpleGraph.IsIntegral` via `G.spectrumMultiset`. -/
theorem isIntegral_iff_spectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsIntegral ↔ ∀ θ ∈ G.spectrumMultiset, ∃ k : ℤ, (k : ℝ) = θ := by
  rw [isIntegral_iff, ← spectrumMultiset_def]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ eq_comm

end IntegralGraph

/-! ### 2. Adjacency Spectrum and Quantum Walks on Finite Abelian Cayley Graphs -/

section AddCayleyAdjSet

variable {G : Type*} [AddGroup G]

/-- The symmetrized loopless connection set `(S ∪ -S) \ {0}` determining adjacency in
`SimpleGraph.addCayley S`. -/
def addCayleyAdjSet (S : Set G) : Set G :=
  (S ∪ -S) \ {0}

/-- Definitional expansion of `SimpleGraph.addCayleyAdjSet`. -/
theorem addCayleyAdjSet_def (S : Set G) : addCayleyAdjSet S = (S ∪ -S) \ {0} := by rfl

/-- Membership characterization of `SimpleGraph.addCayleyAdjSet`. -/
@[simp, grind =]
theorem mem_addCayleyAdjSet_iff (S : Set G) (s : G) :
    s ∈ addCayleyAdjSet S ↔ (s ∈ S ∨ -s ∈ S) ∧ s ≠ 0 := by
  simp [addCayleyAdjSet_def, Set.mem_neg]

/-- `SimpleGraph.addCayleyAdjSet S` is closed under negation. -/
theorem neg_mem_addCayleyAdjSet_iff (S : Set G) (s : G) :
    -s ∈ addCayleyAdjSet S ↔ s ∈ addCayleyAdjSet S := by
  simp [mem_addCayleyAdjSet_iff, or_comm]

/-- `0` never belongs to `SimpleGraph.addCayleyAdjSet S`. -/
theorem zero_notMem_addCayleyAdjSet (S : Set G) : (0 : G) ∉ addCayleyAdjSet S := by
  simp [mem_addCayleyAdjSet_iff]

/-- If `S` is symmetric (`-S = S`) and loopless (`0 ∉ S`), then `addCayleyAdjSet S = S`. -/
theorem addCayleyAdjSet_eq_of_neg_eq {S : Set G} (hSymm : -S = S) (h0 : (0 : G) ∉ S) :
    addCayleyAdjSet S = S := by
  ext s
  have hneg : -s ∈ S ↔ s ∈ S := by
    have hmem : s ∈ -S ↔ s ∈ S := by rw [hSymm]
    simpa [Set.mem_neg] using hmem
  rw [mem_addCayleyAdjSet_iff, hneg, or_self]
  exact ⟨And.left, fun hs ↦ ⟨hs, fun h ↦ h0 (h ▸ hs)⟩⟩

/-- Replacing `S` with `addCayleyAdjSet S` leaves `SimpleGraph.addCayley S` unchanged. -/
theorem addCayley_eq_addCayley_addCayleyAdjSet (S : Set G) :
    addCayley S = addCayley (addCayleyAdjSet S) := by
  rw [addCayleyAdjSet_def, addCayley_erase_zero, addCayley_union, addCayley_neg, sup_idem]

end AddCayleyAdjSet

section AddCayleyEigenvalues

variable {G : Type*} [AddCommGroup G]

/-- In an abelian group, two vertices `u, v : G` are adjacent in `SimpleGraph.addCayley S` if and
only if `v - u ∈ addCayleyAdjSet S`. -/
theorem addCayley_adj_iff_sub_mem_addCayleyAdjSet (S : Set G) {u v : G} :
    (addCayley S).Adj u v ↔ v - u ∈ addCayleyAdjSet S := by
  rw [addCayley_eq_addCayley_addCayleyAdjSet, addCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · simpa [sub_eq_neg_add] using h
    · have h' := (neg_mem_addCayleyAdjSet_iff S (-v + u)).mpr h
      simpa [neg_add_rev, sub_eq_neg_add, add_comm] using h'
  · intro h
    refine ⟨fun heq ↦ ?_, Or.inl (by simpa [sub_eq_neg_add] using h)⟩
    subst heq
    rw [sub_self] at h
    exact zero_notMem_addCayleyAdjSet S h

variable [Fintype G]

/-- The real adjacency eigenvalue `λ_S(χ) = Re (∑ s ∈ addCayleyAdjSet S, χ s)` of
`SimpleGraph.addCayley S` attached to a complex additive character `χ : AddChar G ℂ`. -/
noncomputable def addCayleyAdjEig (S : Set G) (χ : AddChar G ℂ) : ℝ :=
  let _ := Classical.decPred (· ∈ addCayleyAdjSet S)
  (∑ s ∈ Finset.univ.filter (· ∈ addCayleyAdjSet S), χ s).re

/-- Definitional expansion of `SimpleGraph.addCayleyAdjEig`. -/
theorem addCayleyAdjEig_def (S : Set G) (χ : AddChar G ℂ) :
    addCayleyAdjEig S χ =
      (let _ := Classical.decPred (· ∈ addCayleyAdjSet S)
       (∑ s ∈ Finset.univ.filter (· ∈ addCayleyAdjSet S), χ s).re) := by rfl

/-- Because `addCayleyAdjSet S` is symmetric under negation, the character sum
`∑ s ∈ addCayleyAdjSet S, χ s` is real and equals `(addCayleyAdjEig S χ : ℂ)`. -/
theorem ofReal_addCayleyAdjEig (S : Set G) [DecidablePred (· ∈ addCayleyAdjSet S)]
    (χ : AddChar G ℂ) :
    (addCayleyAdjEig S χ : ℂ) = ∑ s ∈ Finset.univ.filter (· ∈ addCayleyAdjSet S), χ s := by
  classical
  have hfilter : Finset.univ.filter (· ∈ addCayleyAdjSet S) =
      @Finset.filter G (· ∈ addCayleyAdjSet S) (Classical.decPred _) Finset.univ := by
    ext x; simp
  rw [addCayleyAdjEig_def, hfilter]
  set T : Finset G := @Finset.filter G (· ∈ addCayleyAdjSet S) (Classical.decPred _) Finset.univ
  have him : (∑ s ∈ T, χ s).im = 0 := by
    have hconj : star (∑ s ∈ T, χ s) = ∑ s ∈ T, χ s := by
      rw [star_sum]
      refine Finset.sum_bij (fun s _ ↦ -s)
        (fun s hs ↦ by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact (neg_mem_addCayleyAdjSet_iff S s).mpr hs)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun s hs ↦ ⟨-s, by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact (neg_mem_addCayleyAdjSet_iff S s).mpr hs, neg_neg s⟩)
        (fun s _ ↦ (χ.map_neg_eq_conj s).symm)
    have him' := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him'
    linarith
  exact Complex.ext rfl (by simp [him])

/-- At the trivial character `0 : AddChar G ℂ`, `addCayleyAdjEig S 0` equals the degree
`(Finset.univ.filter (· ∈ addCayleyAdjSet S)).card`. -/
@[simp]
theorem addCayleyAdjEig_zero_char (S : Set G) [DecidablePred (· ∈ addCayleyAdjSet S)] :
    addCayleyAdjEig S 0 = (Finset.univ.filter (· ∈ addCayleyAdjSet S)).card := by
  apply Complex.ofReal_injective
  rw [ofReal_addCayleyAdjEig]
  simp

/-- Negating an additive character preserves `SimpleGraph.addCayleyAdjEig`. -/
@[simp, grind =]
theorem addCayleyAdjEig_neg_char (S : Set G) (χ : AddChar G ℂ) :
    addCayleyAdjEig S (-χ) = addCayleyAdjEig S χ := by
  classical
  apply Complex.ofReal_injective
  rw [ofReal_addCayleyAdjEig, ofReal_addCayleyAdjEig]
  refine Finset.sum_bij (fun s _ ↦ -s)
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact (neg_mem_addCayleyAdjSet_iff S s).mpr hs)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun s hs ↦ ⟨-s, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact (neg_mem_addCayleyAdjSet_iff S s).mpr hs, neg_neg s⟩)
    (fun s _ ↦ by simp [AddChar.neg_apply])

/-- The sum of `addCayleyAdjEig S χ` over all complex characters `χ : AddChar G ℂ` vanishes
(matching the zero trace of the adjacency matrix). -/
theorem sum_addCayleyAdjEig_eq_zero (S : Set G) :
    ∑ χ : AddChar G ℂ, addCayleyAdjEig S χ = 0 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, Complex.ofReal_sum]
  simp_rw [ofReal_addCayleyAdjEig]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    exact zero_notMem_addCayleyAdjSet S (Finset.mem_filter.mp hs).2
  rw [AddChar.sum_apply_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hs0]

/-- When `S` is symmetric (`-S = S`) and loopless (`0 ∉ S`), `(addCayleyAdjEig S χ : ℂ)` is the
direct character sum over `S`. -/
theorem ofReal_addCayleyAdjEig_eq_sum {S : Set G} [DecidablePred (· ∈ S)]
    (hSymm : -S = S) (h0 : (0 : G) ∉ S) (χ : AddChar G ℂ) :
    (addCayleyAdjEig S χ : ℂ) = ∑ s ∈ Finset.univ.filter (· ∈ S), χ s := by
  classical
  rw [ofReal_addCayleyAdjEig]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp [addCayleyAdjSet_eq_of_neg_eq hSymm h0]

/-- `Finset` specialization of `SimpleGraph.ofReal_addCayleyAdjEig_eq_sum`: for a symmetric,
loopless generating finset `T`, `(addCayleyAdjEig (T : Set G) χ : ℂ) = ∑ s ∈ T, χ s`. -/
theorem ofReal_addCayleyAdjEig_finset {T : Finset G} (hSymm : ∀ s ∈ T, -s ∈ T)
    (h0 : (0 : G) ∉ T) (χ : AddChar G ℂ) :
    (addCayleyAdjEig (T : Set G) χ : ℂ) = ∑ s ∈ T, χ s := by
  classical
  have hset_symm : -(T : Set G) = (T : Set G) := by
    ext s
    exact ⟨fun hs ↦ by simpa using hSymm (-s) (by simpa [Set.mem_neg] using hs),
      fun hs ↦ by simpa [Set.mem_neg] using hSymm s hs⟩
  rw [ofReal_addCayleyAdjEig_eq_sum hset_symm (by simpa using h0)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp

/-- **Character eigenvector equation**: every complex additive character `χ : AddChar G ℂ` is an
eigenvector of `(addCayley S).adjMatrix ℂ` with eigenvalue `(addCayleyAdjEig S χ : ℂ)`. -/
theorem adjMatrix_addCayley_mulVec_addChar (S : Set G) [DecidableRel (addCayley S).Adj]
    (χ : AddChar G ℂ) :
    (addCayley S).adjMatrix ℂ *ᵥ (⇑χ : G → ℂ) = (addCayleyAdjEig S χ : ℂ) • (⇑χ : G → ℂ) := by
  classical
  ext u
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ofReal_addCayleyAdjEig, Finset.sum_mul]
  refine Finset.sum_bij (fun v _ ↦ v - u)
    (fun v hv ↦ by
      rw [mem_neighborFinset, addCayley_adj_iff_sub_mem_addCayleyAdjSet] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun s hs ↦ ⟨u + s, ?_, add_sub_cancel_left u s⟩)
    (fun v _ ↦ by
      rw [← χ.map_add_eq_mul, sub_add_cancel])
  rw [mem_neighborFinset, addCayley_adj_iff_sub_mem_addCayleyAdjSet, add_sub_cancel_left]
  exact (Finset.mem_filter.mp hs).2

end AddCayleyEigenvalues

private noncomputable def addCharFunEquiv (G : Type*) [AddCommGroup G] [Fintype G] :
    (AddChar G ℂ → ℂ) ≃ₗ[ℂ] (G → ℂ) :=
  (AddChar.complexBasis G).equivFun.symm

private lemma addCharFunEquiv_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (c : AddChar G ℂ → ℂ) :
    addCharFunEquiv G c = ∑ χ : AddChar G ℂ, c χ • (⇑χ : G → ℂ) := by
  rw [addCharFunEquiv, (AddChar.complexBasis G).equivFun_symm_apply]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [AddChar.complexBasis_apply]

private lemma addCayley_quantumWalk_series_hasSum {G : Type*} [Fintype G] [DecidableEq G]
    (M : Matrix G G ℂ) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • M ^ k) (NormedSpace.exp M) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M

section AddCayleySpectrumAndWalk

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Complex characteristic polynomial of `SimpleGraph.addCayley S` via `AddChar.complexBasis G`:
`((addCayley S).adjMatrix ℂ).charpoly = ∏ χ : AddChar G ℂ, (X - C (addCayleyAdjEig S χ : ℂ))`. -/
theorem charpoly_adjMatrix_addCayley_complex (S : Set G) [DecidableRel (addCayley S).Adj] :
    ((addCayley S).adjMatrix ℂ).charpoly =
      ∏ χ : AddChar G ℂ, (Polynomial.X - Polynomial.C (addCayleyAdjEig S χ : ℂ)) := by
  let e : (AddChar G ℂ → ℂ) ≃ₗ[ℂ] (G → ℂ) := addCharFunEquiv G
  let D : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ :=
    Matrix.diagonal (fun χ ↦ (addCayleyAdjEig S χ : ℂ))
  have hconj : e.symm.conj ((addCayley S).adjMatrix ℂ).mulVecLin = D.mulVecLin := by
    apply LinearMap.ext
    intro c
    apply e.injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply]
    rw [addCharFunEquiv_apply c, addCharFunEquiv_apply (D *ᵥ c), Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Matrix.mulVec_smul, adjMatrix_addCayley_mulVec_addChar, Matrix.mulVec_diagonal,
      smul_smul, mul_comm (c χ)]
  rw [← Matrix.charpoly_mulVecLin, ← e.symm.charpoly_conj ((addCayley S).adjMatrix ℂ).mulVecLin,
    hconj, Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal]

/-- Real characteristic polynomial of `SimpleGraph.addCayley S`:
`((addCayley S).adjMatrix ℝ).charpoly = ∏ χ : AddChar G ℂ, (X - C (addCayleyAdjEig S χ))`. -/
theorem charpoly_adjMatrix_addCayley (S : Set G) [DecidableRel (addCayley S).Adj] :
    ((addCayley S).adjMatrix ℝ).charpoly =
      ∏ χ : AddChar G ℂ, (Polynomial.X - Polynomial.C (addCayleyAdjEig S χ)) := by
  refine Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective ?_
  have hmap_adj : ((addCayley S).adjMatrix ℝ).map Complex.ofRealHom =
      (addCayley S).adjMatrix ℂ := by
    ext u v
    simp only [Matrix.map_apply, adjMatrix_apply]
    split_ifs <;> simp
  rw [← Matrix.charpoly_map, hmap_adj, charpoly_adjMatrix_addCayley_complex, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  simp

/-- Real adjacency spectrum multiset of `SimpleGraph.addCayley S`:
`(addCayley S).spectrumMultiset = Multiset.map (addCayleyAdjEig S) Finset.univ.val`. -/
theorem spectrumMultiset_addCayley (S : Set G) [DecidableRel (addCayley S).Adj] :
    (addCayley S).spectrumMultiset = Multiset.map (addCayleyAdjEig S) Finset.univ.val := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_addCayley,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  have hsum_eq : ∀ s : Finset (AddChar G ℂ),
      (∑ χ ∈ s, (Polynomial.X - Polynomial.C (addCayleyAdjEig S χ)).roots) =
        Multiset.map (addCayleyAdjEig S) s.val := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons χ s hχ ih =>
      rw [Finset.sum_cons, Polynomial.roots_X_sub_C, Finset.cons_val, Multiset.map_cons,
        Multiset.singleton_add, ih]
  exact hsum_eq Finset.univ

/-- Spectral membership criterion for finite abelian Cayley graphs. -/
theorem mem_spectrumMultiset_addCayley_iff (S : Set G) [DecidableRel (addCayley S).Adj]
    (θ : ℝ) :
    θ ∈ (addCayley S).spectrumMultiset ↔ ∃ χ : AddChar G ℂ, addCayleyAdjEig S χ = θ := by
  rw [spectrumMultiset_addCayley, Multiset.mem_map]
  simp

/-- **Integrality criterion for finite abelian Cayley graphs**: `addCayley S` is integral
if and only if `addCayleyAdjEig S χ` is an integer for every `χ : AddChar G ℂ`. -/
theorem isIntegral_addCayley_iff (S : Set G) [DecidableRel (addCayley S).Adj] :
    (addCayley S).IsIntegral ↔
      ∀ χ : AddChar G ℂ, ∃ k : ℤ, (k : ℝ) = addCayleyAdjEig S χ := by
  rw [isIntegral_iff_spectrumMultiset]
  simp_rw [mem_spectrumMultiset_addCayley_iff]
  exact ⟨fun h χ ↦ h _ ⟨χ, rfl⟩, fun h θ ⟨χ, hχ⟩ ↦ hχ ▸ h χ⟩

/-- Action of the continuous-time quantum walk on `SimpleGraph.addCayley S` on characters:
`(addCayley S).quantumWalk t *ᵥ ⇑χ = exp (i t λ_S(χ)) • ⇑χ`. -/
theorem addCayley_quantumWalk_mulVec_addChar (S : Set G) [DecidableRel (addCayley S).Adj]
    (t : ℝ) (χ : AddChar G ℂ) :
    (addCayley S).quantumWalk t *ᵥ (⇑χ : G → ℂ) =
      Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) • (⇑χ : G → ℂ) := by
  have hpow : ∀ k : ℕ, ((Complex.I * (t : ℂ)) • (addCayley S).adjMatrix ℂ) ^ k *ᵥ (⇑χ : G → ℂ) =
      (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) ^ k • (⇑χ : G → ℂ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
        adjMatrix_addCayley_mulVec_addChar, smul_smul, smul_smul, pow_succ']
      congr 1; ring
  ext u
  let ev : Matrix G G ℂ →+ ℂ :=
    { toFun := fun M ↦ (M *ᵥ (⇑χ : G → ℂ)) u
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec] }
  have hev_cont : Continuous ev := by
    change Continuous fun M : Matrix G G ℂ ↦ ∑ v, M u v * χ v
    fun_prop
  have hs_left := (addCayley_quantumWalk_series_hasSum
    ((Complex.I * (t : ℂ)) • (addCayley S).adjMatrix ℂ)).map ev hev_cont
  dsimp only [Function.comp_def] at hs_left
  have hs_term (k : ℕ) :
      ev (((k.factorial : ℂ)⁻¹) • ((Complex.I * (t : ℂ)) • (addCayley S).adjMatrix ℂ) ^ k) =
        (((Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) ^ k) / (k.factorial : ℂ)) * χ u := by
    simp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, hpow, div_eq_inv_mul]
    ring
  simp_rw [hs_term] at hs_left
  have hs_right : HasSum
      (fun k : ℕ ↦
        (((Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) ^ k) / (k.factorial : ℂ)) * χ u)
      (Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) * χ u) := by
    simpa [Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp
        (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ))).mul_right (χ u)
  have heq := hs_left.unique hs_right
  simpa [ev, quantumWalk_def] using heq

/-- **Fourier formula for the quantum walk transition amplitude** on `SimpleGraph.addCayley S`:
`U(t)_{u, v} = |G|⁻¹ ∑ χ, exp (i t λ_S(χ)) * χ (u - v)`. -/
theorem addCayley_quantumWalk_apply (S : Set G) [DecidableRel (addCayley S).Adj]
    (t : ℝ) (u v : G) :
    (addCayley S).quantumWalk t u v =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ χ : AddChar G ℂ,
          Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) * χ (u - v) := by
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsingle : Pi.single v (1 : ℂ) =
      (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, χ (-v) • (⇑χ : G → ℂ) := by
    ext w
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsum : ∑ χ : AddChar G ℂ, χ (-v) * χ w = ∑ χ : AddChar G ℂ, χ (w - v) := by
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [sub_eq_add_neg, χ.map_add_eq_mul, mul_comm]
    rw [hsum, AddChar.sum_apply_eq_ite]
    by_cases hwv : w = v
    · subst hwv
      simp [sub_self]
    · have hsub : w - v ≠ 0 := sub_ne_zero.mpr hwv
      simp [hwv, hsub]
  have hmul := congrArg (fun x ↦ ((addCayley S).quantumWalk t *ᵥ x) u) hsingle
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec_smul, Matrix.mulVec_sum] at hmul
  simp_rw [Matrix.mulVec_smul, addCayley_quantumWalk_mulVec_addChar, Pi.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hmul
  rw [hmul]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [sub_eq_add_neg, χ.map_add_eq_mul]
  ring

/-- Symmetric Fourier formula for `(addCayley S).quantumWalk t u v` using `χ (v - u)`. -/
theorem addCayley_quantumWalk_apply' (S : Set G) [DecidableRel (addCayley S).Adj]
    (t : ℝ) (u v : G) :
    (addCayley S).quantumWalk t u v =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ χ : AddChar G ℂ,
          Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) * χ (v - u) := by
  rw [quantumWalk_apply_comm, addCayley_quantumWalk_apply]

/-- Fourier formula for the quantum walk amplitude starting at `0`:
`U(t)_{0, v} = |G|⁻¹ ∑ χ, exp (i t λ_S(χ)) * χ v`. -/
theorem addCayley_quantumWalk_apply_zero (S : Set G) [DecidableRel (addCayley S).Adj]
    (t : ℝ) (v : G) :
    (addCayley S).quantumWalk t 0 v =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ χ : AddChar G ℂ,
          Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) * χ v := by
  simpa using addCayley_quantumWalk_apply' S t 0 v

/-- Translation invariance of the quantum walk on `SimpleGraph.addCayley S`. -/
theorem addCayley_quantumWalk_add (S : Set G) [DecidableRel (addCayley S).Adj]
    (t : ℝ) (u v z : G) :
    (addCayley S).quantumWalk t (u + z) (v + z) = (addCayley S).quantumWalk t u v := by
  rw [addCayley_quantumWalk_apply, addCayley_quantumWalk_apply, add_sub_add_right_eq_sub]

/-- **Fourier inversion** for the quantum walk on `SimpleGraph.addCayley S`:
`∑ u : G, (addCayley S).quantumWalk t 0 u * χ (-u) = exp (i t λ_S(χ))`. -/
theorem sum_addCayley_quantumWalk_mul_inv_addChar (S : Set G) [DecidableRel (addCayley S).Adj]
    (t : ℝ) (χ : AddChar G ℂ) :
    ∑ u : G, (addCayley S).quantumWalk t 0 u * χ (-u) =
      Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) := by
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexpand :
      (∑ u : G, (addCayley S).quantumWalk t 0 u * χ (-u)) =
        ∑ ψ : AddChar G ℂ,
          ((Fintype.card G : ℂ)⁻¹ *
            Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S ψ : ℂ))) *
            ∑ u : G, (ψ - χ) u := by
    simp_rw [addCayley_quantumWalk_apply_zero, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_mul _ _ _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [AddChar.sub_apply]
    ring
  rw [hexpand]
  have hinner (ψ : AddChar G ℂ) :
      ((Fintype.card G : ℂ)⁻¹ *
          Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S ψ : ℂ))) *
          (∑ u : G, (ψ - χ) u) =
        if ψ = χ then Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) else 0 := by
    rw [AddChar.sum_eq_ite]
    by_cases hψχ : ψ = χ
    · subst hψχ
      simp [sub_self]
      field_simp [hcard_ne]
    · have hne : ψ - χ ≠ 0 := sub_ne_zero.mpr hψχ
      simp [hψχ, hne]
  simp_rw [hinner, Finset.sum_ite_eq']
  simp

/-- Symmetric Fourier inversion for `SimpleGraph.addCayley S`:
`∑ u : G, (addCayley S).quantumWalk t 0 u * χ u = exp (i t λ_S(χ))`. -/
theorem sum_addCayley_quantumWalk_mul_addChar (S : Set G) [DecidableRel (addCayley S).Adj]
    (t : ℝ) (χ : AddChar G ℂ) :
    ∑ u : G, (addCayley S).quantumWalk t 0 u * χ u =
      Complex.exp (Complex.I * (t : ℂ) * (addCayleyAdjEig S χ : ℂ)) := by
  have h := sum_addCayley_quantumWalk_mul_inv_addChar S t (-χ)
  simpa [AddChar.neg_apply, addCayleyAdjEig_neg_char] using h

end AddCayleySpectrumAndWalk

/-! ### 3. Fractional Revival on Finite Simple Graphs -/

section FractionalRevivalDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` exhibits **`(α, β)`-fractional revival (FR)** from `x` to `y` at time `t` if `x ≠ y`,
`β ≠ 0`, `‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`, and `G.quantumWalk t *ᵥ Pi.single x 1 = α • e_x + β • e_y`. -/
def HasFractionalRevivalAt (α β : ℂ) (x y : V) (t : ℝ) : Prop :=
  x ≠ y ∧ β ≠ 0 ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
    G.quantumWalk t *ᵥ Pi.single x 1 = α • Pi.single x 1 + β • Pi.single y 1

/-- Definitional expansion of `SimpleGraph.HasFractionalRevivalAt`. -/
theorem hasFractionalRevivalAt_def (α β : ℂ) (x y : V) (t : ℝ) :
    G.HasFractionalRevivalAt α β x y t ↔
      x ≠ y ∧ β ≠ 0 ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
        G.quantumWalk t *ᵥ Pi.single x 1 = α • Pi.single x 1 + β • Pi.single y 1 := by rfl

/-- The set of positive times `t > 0` at which `G` exhibits fractional revival from `x` to `y`. -/
def fractionalRevivalTimeSet (x y : V) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∃ α β : ℂ, G.HasFractionalRevivalAt α β x y t}

/-- Definitional expansion of `SimpleGraph.fractionalRevivalTimeSet`. -/
theorem fractionalRevivalTimeSet_def (x y : V) :
    G.fractionalRevivalTimeSet x y =
      {t : ℝ | 0 < t ∧ ∃ α β : ℂ, G.HasFractionalRevivalAt α β x y t} := by rfl

/-- Membership characterization of `SimpleGraph.fractionalRevivalTimeSet`. -/
@[simp, grind =]
theorem mem_fractionalRevivalTimeSet_iff (x y : V) (t : ℝ) :
    t ∈ G.fractionalRevivalTimeSet x y ↔
      0 < t ∧ ∃ α β : ℂ, G.HasFractionalRevivalAt α β x y t := by
  rw [fractionalRevivalTimeSet_def, Set.mem_ofPred_eq]

/-- `G` exhibits **fractional revival (FR)** from `x` to `y` if fractional revival occurs at some
positive time `t > 0`. -/
def HasFractionalRevival (x y : V) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ α β : ℂ, G.HasFractionalRevivalAt α β x y t

/-- Definitional expansion of `SimpleGraph.HasFractionalRevival`. -/
theorem hasFractionalRevival_def (x y : V) :
    G.HasFractionalRevival x y ↔
      ∃ t : ℝ, 0 < t ∧ ∃ α β : ℂ, G.HasFractionalRevivalAt α β x y t := by rfl

/-- `G` exhibits fractional revival from `x` to `y` if and only if
`G.fractionalRevivalTimeSet x y` is nonempty. -/
theorem hasFractionalRevival_iff_nonempty_timeSet (x y : V) :
    G.HasFractionalRevival x y ↔ (G.fractionalRevivalTimeSet x y).Nonempty := by
  simp only [hasFractionalRevival_def, Set.Nonempty, mem_fractionalRevivalTimeSet_iff]

end FractionalRevivalDefs

section FractionalRevivalProps

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Fractional revival requires distinct source and target vertices `x ≠ y`. -/
theorem HasFractionalRevivalAt.ne {α β : ℂ} {x y : V} {t : ℝ}
    (h : G.HasFractionalRevivalAt α β x y t) : x ≠ y := h.1

/-- Fractional revival requires a nonzero transfer amplitude `β ≠ 0`. -/
theorem HasFractionalRevivalAt.beta_ne_zero {α β : ℂ} {x y : V} {t : ℝ}
    (h : G.HasFractionalRevivalAt α β x y t) : β ≠ 0 := h.2.1

/-- Fractional revival amplitudes satisfy the unit-norm identity `‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`. -/
theorem HasFractionalRevivalAt.norm_sq_add_norm_sq {α β : ℂ} {x y : V} {t : ℝ}
    (h : G.HasFractionalRevivalAt α β x y t) : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := h.2.2.1

private lemma quantumWalk_mulVec_single_eq_two_single_of_entries (t : ℝ) {x y : V} (hne : x ≠ y)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (hxx : G.quantumWalk t x x = α)
    (hxy : G.quantumWalk t x y = β) :
    G.quantumWalk t *ᵥ Pi.single x 1 = α • Pi.single x 1 + β • Pi.single y 1 := by
  funext w
  rw [Matrix.mulVec_single_one, Matrix.col_apply, G.quantumWalk_apply_comm t w x]
  by_cases hwx : w = x
  · subst hwx; simp [hxx, Pi.single_eq_of_ne hne]
  · by_cases hwy : w = y
    · subst hwy; simp [hxy, Pi.single_eq_of_ne hne.symm]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hwx, Pi.single_eq_of_ne hwy,
        smul_zero, add_zero]
      have hsplit1 := Finset.add_sum_erase Finset.univ (fun z ↦ ‖G.quantumWalk t x z‖ ^ 2)
        (Finset.mem_univ x)
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase x)
        (fun z ↦ ‖G.quantumWalk t x z‖ ^ 2) (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩)
      rw [G.sum_norm_sq_quantumWalk_eq_one, hxx] at hsplit1
      rw [hxy] at hsplit2
      have hrest : ∑ z ∈ (Finset.univ.erase x).erase y, ‖G.quantumWalk t x z‖ ^ 2 = 0 := by
        linarith
      have hw_mem : w ∈ (Finset.univ.erase x).erase y :=
        Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest w hw_mem
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- Entrywise characterization of `SimpleGraph.HasFractionalRevivalAt`:
`G.HasFractionalRevivalAt α β x y t` holds if and only if `x ≠ y`, `β ≠ 0`, `‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`,
`G.quantumWalk t x x = α`, and `G.quantumWalk t x y = β`. -/
theorem hasFractionalRevivalAt_iff_entries (α β : ℂ) (x y : V) (t : ℝ) :
    G.HasFractionalRevivalAt α β x y t ↔
      x ≠ y ∧ β ≠ 0 ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
        G.quantumWalk t x x = α ∧ G.quantumWalk t x y = β := by
  rw [hasFractionalRevivalAt_def]
  refine and_congr_right fun hne ↦ and_congr_right fun _ ↦ and_congr_right fun hnorm ↦ ⟨?_, ?_⟩
  · intro hmul
    have hx := congrFun hmul x
    have hy := congrFun hmul y
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hx hy
    rw [G.quantumWalk_apply_comm t y x] at hy
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne hne.symm, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hx hy
    exact ⟨hx, hy⟩
  · rintro ⟨hxx, hxy⟩
    exact quantumWalk_mulVec_single_eq_two_single_of_entries t hne hnorm hxx hxy

/-- Fractional revival cannot occur at `t = 0`. -/
theorem HasFractionalRevivalAt.t_ne_zero {α β : ℂ} {x y : V} {t : ℝ}
    (h : G.HasFractionalRevivalAt α β x y t) : t ≠ 0 := by
  intro ht
  subst ht
  obtain ⟨hne, hβ, -, -, hxy⟩ := (G.hasFractionalRevivalAt_iff_entries α β x y 0).mp h
  rw [G.quantumWalk_zero, Matrix.one_apply_ne hne] at hxy
  exact hβ hxy.symm

/-- Unitarity orthogonality constraint on the target diagonal entry `G.quantumWalk t y y`:
if `G.HasFractionalRevivalAt α β x y t`, then `G.quantumWalk t y y = -(star α * β) / star β`. -/
theorem HasFractionalRevivalAt.quantumWalk_diag_eq {α β : ℂ} {x y : V} {t : ℝ}
    (h : G.HasFractionalRevivalAt α β x y t) :
    G.quantumWalk t y y = -(star α * β) / star β := by
  have hentries := (G.hasFractionalRevivalAt_iff_entries α β x y t).mp h
  obtain ⟨hne, hβ, -, hxx, hxy⟩ := hentries
  have horth := congrArg (fun M : Matrix V V ℂ ↦ M x y) (G.quantumWalk_conjTranspose_mul t)
  rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at horth
  have hcol : ∀ w : V, w ≠ x → w ≠ y → G.quantumWalk t w x = 0 := fun w hwx hwy ↦ by
    have hw := congrFun h.2.2.2 w
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hw
    simpa [Pi.single_eq_of_ne hwx, Pi.single_eq_of_ne hwy] using hw
  have hsum_pair :
      ∑ w : V, (G.quantumWalk t)ᴴ x w * G.quantumWalk t w y =
        (G.quantumWalk t)ᴴ x x * G.quantumWalk t x y +
          (G.quantumWalk t)ᴴ x y * G.quantumWalk t y y := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase (Finset.univ.erase x) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩)]
    have hrest : ∑ w ∈ (Finset.univ.erase x).erase y,
        (G.quantumWalk t)ᴴ x w * G.quantumWalk t w y = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      obtain ⟨hwy, hw'⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwx, -⟩ := Finset.mem_erase.mp hw'
      simp [Matrix.conjTranspose_apply, hcol w hwx hwy]
    rw [hrest, add_zero]
  rw [hsum_pair] at horth
  simp only [Matrix.conjTranspose_apply, hxx, G.quantumWalk_apply_comm t y x, hxy] at horth
  have hstar_ne : star β ≠ 0 := star_ne_zero.mpr hβ
  have hmul : star β * G.quantumWalk t y y = -(star α * β) :=
    eq_neg_of_add_eq_zero_right horth
  exact eq_div_of_mul_eq hstar_ne (by rw [mul_comm, hmul])

/-- Whenever `G.quantumWalk t y y = α` (in particular for vertex-transitive or abelian Cayley
graphs), `(α, β)`-fractional revival satisfies `α * star β + star α * β = 0`. -/
theorem HasFractionalRevivalAt.alpha_mul_star_beta_add_of_diag_eq {α β : ℂ} {x y : V} {t : ℝ}
    (h : G.HasFractionalRevivalAt α β x y t) (hdiag : G.quantumWalk t y y = α) :
    α * star β + star α * β = 0 := by
  have hdy := h.quantumWalk_diag_eq
  rw [hdiag] at hdy
  have hstar_ne : star β ≠ 0 := star_ne_zero.mpr h.beta_ne_zero
  have hmul : -(star α * β) = α * star β := (div_eq_iff hstar_ne).mp hdy.symm
  linear_combination -hmul

/-- On any finite abelian Cayley graph `addCayley S`, `(α, β)`-fractional revival forces
`α * star β + star α * β = 0`. -/
theorem HasFractionalRevivalAt.addCayley_alpha_mul_star_beta_add {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Set G} [DecidableRel (addCayley S).Adj]
    {α β : ℂ} {x y : G} {t : ℝ}
    (h : (addCayley S).HasFractionalRevivalAt α β x y t) :
    α * star β + star α * β = 0 := by
  refine h.alpha_mul_star_beta_add_of_diag_eq ?_
  have hxx := ((addCayley S).hasFractionalRevivalAt_iff_entries α β x y t).mp h |>.2.2.2.1
  calc (addCayley S).quantumWalk t y y
      = (addCayley S).quantumWalk t (x + (y - x)) (x + (y - x)) := by
        simp [add_sub_cancel]
    _ = (addCayley S).quantumWalk t x x := addCayley_quantumWalk_add S t x x (y - x)
    _ = α := hxx

/-- **Time reversal** for fractional revival: `G.HasFractionalRevivalAt α β x y t` implies
`G.HasFractionalRevivalAt (star α) (star β) x y (-t)`. -/
theorem HasFractionalRevivalAt.neg_time {α β : ℂ} {x y : V} {t : ℝ}
    (h : G.HasFractionalRevivalAt α β x y t) :
    G.HasFractionalRevivalAt (star α) (star β) x y (-t) := by
  obtain ⟨hne, hβ, hnorm, hxx, hxy⟩ := (G.hasFractionalRevivalAt_iff_entries α β x y t).mp h
  rw [hasFractionalRevivalAt_iff_entries]
  refine ⟨hne, star_ne_zero.mpr hβ, by simpa using hnorm, ?_, ?_⟩
  · have hct := congrArg (fun M : Matrix V V ℂ ↦ M x x) (G.quantumWalk_conjTranspose t)
    simpa [Matrix.conjTranspose_apply, hxx] using hct.symm
  · have hct := congrArg (fun M : Matrix V V ℂ ↦ M x y) (G.quantumWalk_conjTranspose t)
    rw [Matrix.conjTranspose_apply, G.quantumWalk_apply_comm t y x, hxy] at hct
    exact hct.symm

/-- **General vertex-swap symmetry with transformed diagonal amplitude**: for any finite simple
graph `G`, `G.HasFractionalRevivalAt α β x y t` implies
`G.HasFractionalRevivalAt (-(star α * β) / star β) β y x t`. -/
theorem HasFractionalRevivalAt.symm_with {α β : ℂ} {x y : V} {t : ℝ}
    (h : G.HasFractionalRevivalAt α β x y t) :
    G.HasFractionalRevivalAt (-(star α * β) / star β) β y x t := by
  obtain ⟨hne, hβ, hnorm, -, hxy⟩ := (G.hasFractionalRevivalAt_iff_entries α β x y t).mp h
  have hyy := h.quantumWalk_diag_eq
  have hnorm' : ‖-(star α * β) / star β‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have hnb : ‖β‖ ≠ 0 := norm_ne_zero_iff.mpr hβ
    have hna : ‖-(star α * β) / star β‖ = ‖α‖ := by
      rw [norm_div, norm_neg, norm_mul, norm_star, norm_star, mul_div_cancel_right₀ _ hnb]
    rw [hna, hnorm]
  rw [hasFractionalRevivalAt_iff_entries]
  exact ⟨hne.symm, hβ, hnorm', hyy, by rw [G.quantumWalk_apply_comm t y x, hxy]⟩

/-- On an abelian Cayley graph `addCayley S`, fractional revival at `(α, β, t)` is symmetric in
`x` and `y` with the same amplitudes `(α, β)`. -/
theorem HasFractionalRevivalAt.addCayley_symm {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Set G} [DecidableRel (addCayley S).Adj] {α β : ℂ} {x y : G} {t : ℝ}
    (h : (addCayley S).HasFractionalRevivalAt α β x y t) :
    (addCayley S).HasFractionalRevivalAt α β y x t := by
  obtain ⟨hne, hβ, hnorm, hxx, hxy⟩ :=
    ((addCayley S).hasFractionalRevivalAt_iff_entries α β x y t).mp h
  rw [hasFractionalRevivalAt_iff_entries]
  refine ⟨hne.symm, hβ, hnorm, ?_, ?_⟩
  · calc (addCayley S).quantumWalk t y y
        = (addCayley S).quantumWalk t (x + (y - x)) (x + (y - x)) := by simp [add_sub_cancel]
      _ = (addCayley S).quantumWalk t x x := addCayley_quantumWalk_add S t x x (y - x)
      _ = α := hxx
  · rw [quantumWalk_apply_comm, hxy]

/-- Fractional revival (`HasFractionalRevival`) is symmetric in `x` and `y` on every finite simple
graph `G`. -/
theorem HasFractionalRevival.symm {x y : V} (h : G.HasFractionalRevival x y) :
    G.HasFractionalRevival y x := by
  obtain ⟨t, ht, α, β, hfr⟩ := h
  exact ⟨t, ht, -(star α * β) / star β, β, hfr.symm_with⟩

/-- **PST reduction**: for `t > 0`, `0`-diagonal fractional revival from `x` to `y` at time `t`
coincides with perfect state transfer from `x` to `y` at time `t`. -/
theorem hasFractionalRevivalAt_zero_iff_hasPerfectStateTransferAt {x y : V} {t : ℝ}
    (ht : 0 < t) :
    (∃ β : ℂ, G.HasFractionalRevivalAt 0 β x y t) ↔ G.HasPerfectStateTransferAt x y t := by
  rw [hasPerfectStateTransferAt_def]
  simp only [hasFractionalRevivalAt_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, zero_smul]
  constructor
  · rintro ⟨β, hne, -, hnorm, hmul⟩
    have hβ1 : ‖β‖ = 1 := by nlinarith [norm_nonneg β]
    exact ⟨hne, ht, β, hβ1, hmul⟩
  · rintro ⟨hne, -, β, hβ1, hmul⟩
    have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ1
    exact ⟨β, hne, hβ_ne, by rw [hβ1, one_pow], hmul⟩

/-- Perfect state transfer at time `t` yields `0`-diagonal fractional revival at time `t`. -/
theorem HasPerfectStateTransferAt.hasFractionalRevivalAt_zero {x y : V} {t : ℝ}
    (h : G.HasPerfectStateTransferAt x y t) :
    ∃ β : ℂ, G.HasFractionalRevivalAt 0 β x y t :=
  (G.hasFractionalRevivalAt_zero_iff_hasPerfectStateTransferAt
    ((hasPerfectStateTransferAt_def G x y t).mp h).2.1).mpr h

/-- Perfect state transfer implies fractional revival. -/
theorem HasPerfectStateTransfer.hasFractionalRevival {x y : V}
    (h : G.HasPerfectStateTransfer x y) : G.HasFractionalRevival x y := by
  rw [hasPerfectStateTransfer_def] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨β, hfr⟩ := ht.hasFractionalRevivalAt_zero
  exact ⟨t, ((hasPerfectStateTransferAt_def G x y t).mp ht).2.1, 0, β, hfr⟩

/-- By time reversal, fractional revival at any real time `t : ℝ` is equivalent to fractional
revival at a positive time `t > 0`. -/
theorem hasFractionalRevival_iff_exists_real_time (x y : V) :
    (∃ t : ℝ, ∃ α β : ℂ, G.HasFractionalRevivalAt α β x y t) ↔ G.HasFractionalRevival x y := by
  constructor
  · rintro ⟨t, α, β, hfr⟩
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact ⟨-t, neg_pos.mpr hlt, star α, star β, hfr.neg_time⟩
    · exact False.elim (hfr.t_ne_zero rfl)
    · exact ⟨t, hgt, α, β, hfr⟩
  · rintro ⟨t, -, α, β, hfr⟩
    exact ⟨t, α, β, hfr⟩

end FractionalRevivalProps

section FractionalRevivalIso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Graph isomorphisms preserve `HasFractionalRevivalAt`. -/
theorem Iso.hasFractionalRevivalAt_iff (e : G ≃g H) (α β : ℂ) (x y : V) (t : ℝ) :
    H.HasFractionalRevivalAt α β (e x) (e y) t ↔ G.HasFractionalRevivalAt α β x y t := by
  simp only [hasFractionalRevivalAt_iff_entries, e.quantumWalk_apply, e.injective.ne_iff]

/-- Graph isomorphisms preserve `HasFractionalRevival`. -/
theorem Iso.hasFractionalRevival_iff (e : G ≃g H) (x y : V) :
    H.HasFractionalRevival (e x) (e y) ↔ G.HasFractionalRevival x y := by
  simp only [hasFractionalRevival_def, e.hasFractionalRevivalAt_iff]

end FractionalRevivalIso

/-! ### 4. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- Positive witness: `pathGraph 2` (`K₂`) is integral (eigenvalues `±1`). -/
theorem isIntegral_pathGraph_two : (pathGraph 2).IsIntegral := by
  rw [isIntegral_iff_spectrumMultiset]
  intro θ hθ
  rw [mem_spectrumMultiset_iff_eval_charpoly_eq_zero, charpoly_adjMatrix_pathGraph_two] at hθ
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hθ
  have hfac : (θ - 1) * (θ + 1) = 0 := by linear_combination hθ
  rcases mul_eq_zero.mp hfac with hm | hp
  · exact ⟨1, by push_cast; linarith⟩
  · exact ⟨-1, by push_cast; linarith⟩

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx : x.val = 0 ∨ x.val = 1 := by
    have hlt := ZMod.val_lt x
    omega
  rcases hx with h0 | h1
  · left; exact ZMod.val_injective 2 (by simp [h0])
  · right; exact ZMod.val_injective 2 (by rw [h1]; decide)

private lemma stdAddChar_two_one : (ZMod.stdAddChar (N := 2)) 1 = -1 := by
  have h := ZMod.stdAddChar_coe (N := 2) 1
  simp only [Int.cast_one, mul_one, Nat.cast_ofNat] at h
  rw [h, show 2 * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

private lemma addChar_zmod_two_dichotomy (χ : AddChar (ZMod 2) ℂ) :
    χ = 0 ∨ χ = ZMod.stdAddChar := by
  have hsq : χ 1 ^ 2 = 1 := by
    rw [← χ.map_nsmul_eq_pow]
    have h2 : 2 • (1 : ZMod 2) = 0 := by decide
    rw [h2, χ.map_zero_eq_one]
  have hfac : (χ 1 - 1) * (χ 1 + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hm | hp
  · left
    ext x
    rcases zmod_two_cases x with rfl | rfl
    · simp
    · simp [sub_eq_zero.mp hm]
  · right
    ext x
    rcases zmod_two_cases x with rfl | rfl
    · simp
    · rw [eq_neg_of_add_eq_zero_left hp, stdAddChar_two_one]

private lemma stdAddChar_two_ne_zero : (ZMod.stdAddChar (N := 2)) ≠ 0 := by
  intro h0
  have h1 : (ZMod.stdAddChar (N := 2)) 1 = (0 : AddChar (ZMod 2) ℂ) 1 :=
    DFunLike.congr_fun h0 1
  rw [stdAddChar_two_one, AddChar.zero_apply] at h1
  norm_num at h1

private lemma addCayleyAdjEig_zmod_two (χ : AddChar (ZMod 2) ℂ) :
    addCayleyAdjEig ({1} : Set (ZMod 2)) χ = if χ = 0 then 1 else -1 := by
  have hsymm : -({1} : Set (ZMod 2)) = {1} := by
    ext x
    rcases zmod_two_cases x with rfl | rfl <;> simp
  have h0 : (0 : ZMod 2) ∉ ({1} : Set (ZMod 2)) := by simp
  have hfilter : Finset.univ.filter (· ∈ ({1} : Set (ZMod 2))) = {1} := by
    ext x
    rcases zmod_two_cases x with rfl | rfl <;> simp
  have hc : (addCayleyAdjEig ({1} : Set (ZMod 2)) χ : ℂ) = χ 1 := by
    rw [ofReal_addCayleyAdjEig_eq_sum hsymm h0, hfilter, Finset.sum_singleton]
  rcases addChar_zmod_two_dichotomy χ with rfl | rfl
  · simp only [↓reduceIte]
    apply Complex.ofReal_injective
    rw [hc, AddChar.zero_apply, Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h stdAddChar_two_ne_zero]
    apply Complex.ofReal_injective
    rw [hc, stdAddChar_two_one, Complex.ofReal_neg, Complex.ofReal_one]

private lemma quantumWalk_addCayley_zmod_two (t : ℝ) (v : ZMod 2) :
    (addCayley ({1} : Set (ZMod 2))).quantumWalk t 0 v =
      if v = 0 then Complex.cos t else Complex.I * Complex.sin t := by
  have hne : (0 : AddChar (ZMod 2) ℂ) ≠ ZMod.stdAddChar := stdAddChar_two_ne_zero.symm
  have huniv : (Finset.univ : Finset (AddChar (ZMod 2) ℂ)) = {0, ZMod.stdAddChar} := by
    ext χ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact addChar_zmod_two_dichotomy χ
  rw [addCayley_quantumWalk_apply_zero, huniv, Finset.sum_pair hne, ZMod.card,
    addCayleyAdjEig_zmod_two 0, addCayleyAdjEig_zmod_two ZMod.stdAddChar,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h stdAddChar_two_ne_zero]
  rcases zmod_two_cases v with rfl | rfl
  · simp only [↓reduceIte, AddChar.map_zero_eq_one, mul_one,
      Complex.ofReal_one, Complex.ofReal_neg, mul_neg, Nat.cast_ofNat, Complex.cos]
    ring_nf
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, AddChar.zero_apply, mul_one,
      stdAddChar_two_one, Complex.ofReal_one, Complex.ofReal_neg, mul_neg, Nat.cast_ofNat,
      Complex.sin]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [Complex.I_ne_zero]
    linear_combination
      (Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-(Complex.I * (t : ℂ)))) * hI

/-- Positive witness: on `ZMod 2`, `addCayley {1}` exhibits `(cos t, i sin t)`-fractional revival
from `0` to `1` at every time `t : ℝ` with `Real.sin t ≠ 0`. -/
theorem hasFractionalRevivalAt_addCayley_zmodTwo {t : ℝ} (ht : Real.sin t ≠ 0) :
    (addCayley ({1} : Set (ZMod 2))).HasFractionalRevivalAt
      (Complex.cos t) (Complex.I * Complex.sin t) 0 1 t := by
  rw [hasFractionalRevivalAt_iff_entries]
  refine ⟨by decide, mul_ne_zero Complex.I_ne_zero ?_, ?_, ?_, ?_⟩
  · simpa [Complex.ofReal_sin] using Complex.ofReal_ne_zero.mpr ht
  · rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  · rw [quantumWalk_addCayley_zmod_two, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [quantumWalk_addCayley_zmod_two, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]

/-- Positive concrete-time witness: `addCayley ({1} : Set (ZMod 2))` exhibits fractional revival
from `0` to `1` at `t = π / 3`. -/
theorem hasFractionalRevivalAt_addCayley_zmodTwo_pi_div_three :
    (addCayley ({1} : Set (ZMod 2))).HasFractionalRevivalAt
      (Complex.cos (Real.pi / 3 : ℝ)) (Complex.I * Complex.sin (Real.pi / 3 : ℝ))
      0 1 (Real.pi / 3) :=
  hasFractionalRevivalAt_addCayley_zmodTwo (by
    rw [Real.sin_pi_div_three]
    positivity)

/-- Positive witness: `addCayley ({1} : Set (ZMod 2))` exhibits fractional revival between `0`
and `1`. -/
theorem hasFractionalRevival_addCayley_zmodTwo :
    (addCayley ({1} : Set (ZMod 2))).HasFractionalRevival 0 1 :=
  ⟨Real.pi / 3, by positivity, Complex.cos (Real.pi / 3 : ℝ),
    Complex.I * Complex.sin (Real.pi / 3 : ℝ),
    hasFractionalRevivalAt_addCayley_zmodTwo_pi_div_three⟩

/-- Negative witness on a nontrivial graph: `addCayley ({1} : Set (ZMod 2))` does not exhibit
fractional revival from `0` to `1` at `t = π`. -/
theorem not_hasFractionalRevivalAt_addCayley_zmodTwo_pi (α β : ℂ) :
    ¬ (addCayley ({1} : Set (ZMod 2))).HasFractionalRevivalAt α β 0 1 Real.pi := by
  intro h
  obtain ⟨-, hβ, -, -, h01⟩ :=
    ((addCayley ({1} : Set (ZMod 2))).hasFractionalRevivalAt_iff_entries α β 0 1 Real.pi).mp h
  rw [quantumWalk_addCayley_zmod_two, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    ← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero, mul_zero] at h01
  exact hβ h01.symm

/-- Negative witness: no single-vertex (`Unique`) graph exhibits fractional revival. -/
theorem not_hasFractionalRevival_of_unique {V : Type*} [Fintype V] [DecidableEq V] [Unique V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    ¬ G.HasFractionalRevival x y := by
  rintro ⟨_, _, _, _, h⟩
  exact h.ne (Subsingleton.elim x y)

end ConcreteWitnesses

end SimpleGraph
