module

public import PaperLib.Combinatorics.SpectralGraph.BabaiCayleySpectrum
public import PaperLib.Combinatorics.SpectralGraph.WeightedHoffmanExt
public import PaperLib.RepresentationTheory.Character.NormalCayleySpectrum
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Normal Cayley Weighted Adjacency Bridges and Extreme Character Eigenvalues

Bridges `RepresentationTheory.realRightWalkMatrix` and `RepresentationTheory.cayleyEigenvalue`
(`PaperLib.RepresentationTheory.Character.NormalCayleySpectrum`) with
`SimpleGraph.weightedAdjSet`, `Matrix.HasConstRowSum`, `SimpleGraph.weightedMinEigenvalue`
(`PaperLib.Combinatorics.SpectralGraph.WeightedHoffman`), and
`TauCeti.irreducibleRepresentation` / `TauCeti.characterTable`, proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.realRightWalkMatrix_mem_weightedAdjSet`
* `RepresentationTheory.hasConstRowSum_realRightWalkMatrix`,
  `RepresentationTheory.weightedDegree_comp_mk`,
  `RepresentationTheory.hasConstRowSum_realRightWalkMatrix_conjClasses`,
  `RepresentationTheory.cayleyEigenvalue_irreducibleRepresentation`,
  `RepresentationTheory.cayleyEigenvalue_comp_mk_irreducibleRepresentation`
* `Matrix.IsSymm.range_eigenvalues₀_eq_spectrum`
* `SimpleGraph.exists_eigenvalues₀_zero_realRightWalkMatrix`,
  `SimpleGraph.exists_weightedMinEigenvalue_realRightWalkMatrix`,
  `SimpleGraph.exists_weightedMinEigenvalue_realRightWalkMatrix_irreducibleRepresentation`,
  `SimpleGraph.permFinThreeTransWeight_weightedHoffman_benchmark`

## References

* Anirban Banerjee, Abisek Dewan, Rajiv Mishra, *Even-Intersecting Families of Permutations*,
  arXiv:2609.21645 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace SimpleGraph

/-- A real, inversion-symmetric, conjugation-invariant walk matrix
`RepresentationTheory.realRightWalkMatrix ω` with `ω 1 = 0` and off-identity support inside `S`
belongs to `(mulCayley S).weightedAdjSet`. -/
theorem realRightWalkMatrix_mem_weightedAdjSet {G : Type*} [Group G] {ω : G → ℝ}
    (hinv : ∀ g : G, ω g⁻¹ = ω g) (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (h1 : ω 1 = 0)
    {S : Set G} (hsupp : ∀ g : G, g ≠ 1 → ω g ≠ 0 → g ∈ S) :
    RepresentationTheory.realRightWalkMatrix ω ∈ (mulCayley S).weightedAdjSet := by
  refine ⟨(RepresentationTheory.isHermitian_realRightWalkMatrix hinv).isSymm, fun u ↦ ?_,
    fun u v huv hna ↦ ?_⟩
  · simpa [RepresentationTheory.realRightWalkMatrix_apply] using h1
  · simp only [RepresentationTheory.realRightWalkMatrix_apply]
    by_contra hne
    have hconj_entry : ω (u⁻¹ * v) = ω (v * u⁻¹) := by
      simpa [mul_assoc] using hconj (v * u⁻¹) u⁻¹
    have hne' : ω (u⁻¹ * v) ≠ 0 := hconj_entry ▸ hne
    have huv1 : u⁻¹ * v ≠ 1 := fun h1' ↦ huv (inv_mul_eq_one.mp h1')
    exact hna ((mulCayley_adj S u v).mpr ⟨huv, Or.inl (hsupp (u⁻¹ * v) huv1 hne')⟩)

end SimpleGraph

namespace RepresentationTheory

open TauCeti

/-- Every real right walk matrix `realRightWalkMatrix ω` has constant row sum
`weightedDegree ω`. -/
theorem hasConstRowSum_realRightWalkMatrix {G : Type*} [Group G] [Fintype G] (ω : G → ℝ) :
    (realRightWalkMatrix ω).HasConstRowSum (weightedDegree ω) := by
  rw [Matrix.hasConstRowSum_iff]
  intro s
  rw [weightedDegree_def]
  exact Fintype.sum_equiv (Equiv.mulRight s⁻¹) _ _ fun _ ↦ rfl

/-- Total weighted degree of a conjugacy-class weight `fun g ↦ c (ConjClasses.mk g)`. -/
theorem weightedDegree_comp_mk {G R : Type*} [Group G] [Fintype G] [Fintype (ConjClasses G)]
    [Semiring R] (c : ConjClasses G → R) :
    weightedDegree (fun g ↦ c (ConjClasses.mk g)) =
      ∑ C : ConjClasses G, (Nat.card C.carrier : R) * c C := by
  rw [weightedDegree_def]
  have hcf :=
    ClassFunction.sum_eq_sum_conjClasses (ClassFunction.ofConjClasses (k := R) (G := G) c)
  simpa [ClassFunction.ofConjClasses_apply, ClassFunction.toConjClasses_ofConjClasses] using hcf

/-- Constant row sum of `realRightWalkMatrix (fun g ↦ c (ConjClasses.mk g))` expressed directly
as a weighted sum over `ConjClasses G`. -/
theorem hasConstRowSum_realRightWalkMatrix_conjClasses {G : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)] (c : ConjClasses G → ℝ) :
    (realRightWalkMatrix fun g ↦ c (ConjClasses.mk g)).HasConstRowSum
      (∑ C : ConjClasses G, (Nat.card C.carrier : ℝ) * c C) := by
  simpa [weightedDegree_comp_mk c] using
    hasConstRowSum_realRightWalkMatrix (fun g ↦ c (ConjClasses.mk g))

/-- Evaluating `cayleyEigenvalue` at `TauCeti.irreducibleRepresentation ℂ i` expresses it via
`TauCeti.irreducibleCharacter` and `TauCeti.characterDegree`. -/
theorem cayleyEigenvalue_irreducibleRepresentation {G : Type*} [Group G] [Fintype G]
    (ω : G → ℂ) (i : Fin (Nat.card (ConjClasses G))) :
    cayleyEigenvalue ω (irreducibleRepresentation ℂ (G := G) i) =
      (∑ g : G, ω g * irreducibleCharacter ℂ i g) / (characterDegree ℂ (G := G) i : ℂ) := by
  rw [cayleyEigenvalue_def, character_irreducibleRepresentation, Module.finrank_fin_fun]

/-- Class-function specialization of `cayleyEigenvalue` at `TauCeti.irreducibleRepresentation`
using `TauCeti.characterTable`. -/
theorem cayleyEigenvalue_comp_mk_irreducibleRepresentation {G : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)] (c : ConjClasses G → ℂ) (i : Fin (Nat.card (ConjClasses G))) :
    cayleyEigenvalue (fun g ↦ c (ConjClasses.mk g)) (irreducibleRepresentation ℂ (G := G) i) =
      (∑ C : ConjClasses G, (Nat.card C.carrier : ℂ) * c C * characterTable ℂ G i C) /
        (characterDegree ℂ (G := G) i : ℂ) := by
  rw [cayleyEigenvalue_irreducibleRepresentation]
  congr 1
  have hcf := ClassFunction.sum_eq_sum_conjClasses
    (ClassFunction.ofConjClasses (k := ℂ) (G := G) fun C ↦ c C * characterTable ℂ G i C)
  simpa [ClassFunction.ofConjClasses_apply, ClassFunction.toConjClasses_ofConjClasses,
    characterTable_apply, mul_assoc] using hcf

end RepresentationTheory

namespace Matrix

/-- For any real symmetric matrix `A`, the range of its ordered eigenvalues `eigenvalues₀`
equals `spectrum ℝ A`. -/
theorem IsSymm.range_eigenvalues₀_eq_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    Set.range hA.isHermitian.eigenvalues₀ = spectrum ℝ A := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hfun : hA.isHermitian.eigenvalues₀ = hA.isHermitian.eigenvalues ∘ e :=
    funext fun k ↦ (hA.isHermitian.eigenvalues_apply_equivOfCardEq k).symm
  rw [hfun, e.surjective.range_comp, hA.isHermitian.spectrum_real_eq_range_eigenvalues]

end Matrix

namespace SimpleGraph

open RepresentationTheory TauCeti

private lemma isInv_of_isSymm_realRightWalkMatrix {G : Type*} [Group G] {ω : G → ℝ}
    (hS : (realRightWalkMatrix ω).IsSymm) (g : G) : ω g⁻¹ = ω g := by
  have h := congrFun (congrFun hS.eq g) 1
  simpa [realRightWalkMatrix_apply] using h.symm

/-- The largest eigenvalue `eigenvalues₀ ⟨0, _⟩` of a symmetric conjugation-invariant
`realRightWalkMatrix ω` equals `max_i Re(cayleyEigenvalue ω (ρ i))` over any complete family of
irreducible complex representations. -/
theorem exists_eigenvalues₀_zero_realRightWalkMatrix {G ι : Type*} [Group G] [Fintype G]
    [DecidableEq G] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {ω : G → ℝ}
    (hS : (realRightWalkMatrix ω).IsSymm) (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    (∃ i : ι, hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re) ∧
      ∀ i : ι, (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re ≤
        hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hinv := isInv_of_isSymm_realRightWalkMatrix hS
  have hr : Set.range hS.isHermitian.eigenvalues₀ =
      Set.range fun i : ι ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re := by
    rw [hS.range_eigenvalues₀_eq_spectrum,
      spectrum_realRightWalkMatrix ρ hind hcard hinv hconj]
  have hmem : ∀ x, x ∈ Set.range hS.isHermitian.eigenvalues₀ ↔
      x ∈ Set.range fun i : ι ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re :=
    Set.ext_iff.mp hr
  refine ⟨?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (hmem _).mp ⟨⟨0, Fintype.card_pos⟩, rfl⟩
    exact ⟨i, hi.symm⟩
  · obtain ⟨k, hk⟩ := (hmem _).mpr ⟨i, rfl⟩
    dsimp only at hk
    rw [← hk]
    exact hS.isHermitian.eigenvalues₀_antitone k.zero_le

/-- The least eigenvalue `weightedMinEigenvalue hS` of a symmetric conjugation-invariant
`realRightWalkMatrix ω` equals `min_i Re(cayleyEigenvalue ω (ρ i))` over any complete family of
irreducible complex representations. -/
theorem exists_weightedMinEigenvalue_realRightWalkMatrix {G ι : Type*} [Group G] [Fintype G]
    [DecidableEq G] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {ω : G → ℝ}
    (hS : (realRightWalkMatrix ω).IsSymm) (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    (∃ i : ι, weightedMinEigenvalue hS =
        (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re) ∧
      ∀ i : ι, weightedMinEigenvalue hS ≤
        (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re := by
  have hinv := isInv_of_isSymm_realRightWalkMatrix hS
  have hr : Set.range hS.isHermitian.eigenvalues₀ =
      Set.range fun i : ι ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re := by
    rw [hS.range_eigenvalues₀_eq_spectrum,
      spectrum_realRightWalkMatrix ρ hind hcard hinv hconj]
  have hmem : ∀ x, x ∈ Set.range hS.isHermitian.eigenvalues₀ ↔
      x ∈ Set.range fun i : ι ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re :=
    Set.ext_iff.mp hr
  refine ⟨?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ :=
      (hmem _).mp ⟨⟨Fintype.card G - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, rfl⟩
    exact ⟨i, (weightedMinEigenvalue_def hS).trans hi.symm⟩
  · obtain ⟨k, hk⟩ := (hmem _).mpr ⟨i, rfl⟩
    dsimp only at hk
    rw [weightedMinEigenvalue_def, ← hk]
    exact hS.isHermitian.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.is_lt)

/-- Specialization of `exists_weightedMinEigenvalue_realRightWalkMatrix` to the canonical
character-table representations `TauCeti.irreducibleRepresentation ℂ`. -/
theorem exists_weightedMinEigenvalue_realRightWalkMatrix_irreducibleRepresentation
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ω : G → ℝ}
    (hS : (realRightWalkMatrix ω).IsSymm) (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    (∃ i : Fin (Nat.card (ConjClasses G)), weightedMinEigenvalue hS =
        (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (irreducibleRepresentation ℂ (G := G) i)).re) ∧
      ∀ i : Fin (Nat.card (ConjClasses G)), weightedMinEigenvalue hS ≤
        (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (irreducibleRepresentation ℂ (G := G) i)).re :=
  exists_weightedMinEigenvalue_realRightWalkMatrix (irreducibleRepresentation ℂ (G := G))
    (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _) hS hconj

/-- **Non-abelian `S_3` weighted Hoffman benchmark**: combining `permFinThreeTransWeight`,
`permFinThreeSwapSet`, and `spectrum_realRightWalkMatrix_transposition`, the alternating subgroup
`{σ : Perm (Fin 3) | Equiv.Perm.sign σ = 1}` has size `3`, attains equality in the weighted Hoffman
ratio bound `(3 - (-3)) * |I| = 6 * 3` for `mulCayley permFinThreeSwapSet`, and its balanced
characteristic vector lies in the `-3`-eigenspace of `realRightWalkMatrix permFinThreeTransWeight`.
-/
theorem permFinThreeTransWeight_weightedHoffman_benchmark :
    let W := realRightWalkMatrix permFinThreeTransWeight
    let G := mulCayley permFinThreeSwapSet
    let I : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ = 1
    (∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ) ∧
      (∃ hW : W ∈ G.weightedAdjSet, W.HasConstRowSum 3 ∧ weightedMinEigenvalue hW.1 = -3 ∧
        G.IsIndepSet (I : Set (Equiv.Perm (Fin 3))) ∧ G.indepNum = 3 ∧
        balancedCharVec I ≠ 0 ∧
        balancedCharVec I ∈ Module.End.eigenspace (Matrix.toLin' W) (-3)) := by
  intro W G I
  have hinv : ∀ g : Equiv.Perm (Fin 3),
      permFinThreeTransWeight g⁻¹ = permFinThreeTransWeight g :=
    isSymmetric_of_isConjInvariant_permFinThree isConjInvariant_permFinThreeTransWeight
  have h1 : permFinThreeTransWeight 1 = 0 := by
    change (if Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = -1 then (1 : ℝ) else 0) = 0
    simp
  have hsupp : ∀ g : Equiv.Perm (Fin 3),
      g ≠ 1 → permFinThreeTransWeight g ≠ 0 → g ∈ permFinThreeSwapSet := by
    intro g _ hne
    have hs : Equiv.Perm.sign g = -1 := by
      by_contra hns
      exact hne (by
        change (if Equiv.Perm.sign g = -1 then (1 : ℝ) else 0) = 0
        simp [hns])
    clear hne
    revert g hs
    decide
  have hW : W ∈ G.weightedAdjSet :=
    realRightWalkMatrix_mem_weightedAdjSet hinv isConjInvariant_permFinThreeTransWeight h1 hsupp
  have hdeg : weightedDegree permFinThreeTransWeight = 3 := by
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
        Equiv.Perm.sign σ = -1).card = 3 := by decide
    have hsum : ∑ σ : Equiv.Perm (Fin 3), permFinThreeTransWeight σ = 3 := by
      change ∑ σ : Equiv.Perm (Fin 3), (if Equiv.Perm.sign σ = -1 then (1 : ℝ) else 0) = 3
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      norm_num
    simpa [weightedDegree_def] using hsum
  have hd : W.HasConstRowSum 3 := hdeg ▸ hasConstRowSum_realRightWalkMatrix permFinThreeTransWeight
  have hr : Set.range hW.1.isHermitian.eigenvalues₀ = ({3, -3, 0} : Set ℝ) := by
    rw [hW.1.range_eigenvalues₀_eq_spectrum, spectrum_realRightWalkMatrix_transposition]
  have hμ : weightedMinEigenvalue hW.1 = -3 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := (Set.ext_iff.mp hr (-3)).mpr (by simp)
      rw [weightedMinEigenvalue_def, ← hk]
      exact hW.1.isHermitian.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.is_lt)
    · have hmem : weightedMinEigenvalue hW.1 ∈ ({3, -3, 0} : Set ℝ) := by
        rw [← hr, weightedMinEigenvalue_def]
        exact ⟨_, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h <;> linarith
  have hI : G.IsIndepSet (I : Set (Equiv.Perm (Fin 3))) := by
    intro σ hσ τ hτ hne hadj
    rw [Finset.mem_coe, Finset.mem_filter] at hσ hτ
    rw [mulCayley_adj_iff_inv_mul_mem permFinThreeSwapSet_symm one_notMem_permFinThreeSwapSet]
      at hadj
    have hsign_one : Equiv.Perm.sign (σ⁻¹ * τ) = 1 := by
      simp [Equiv.Perm.sign_mul, hσ.2, hτ.2]
    have hsign_neg : ∀ x : Equiv.Perm (Fin 3), x ∈ permFinThreeSwapSet →
        Equiv.Perm.sign x = -1 := by decide
    have hneg := hsign_neg (σ⁻¹ * τ) hadj
    rw [hsign_one] at hneg
    exact absurd hneg (by decide)
  have hcardI : #I = 3 := by decide
  have hindep : G.indepNum = 3 := by
    refine le_antisymm ?_ (le_trans (le_of_eq hcardI.symm) hI.card_le_indepNum)
    have hb := indepNum_le_weighted_hoffman_ratio_of_pos hW hd (by norm_num : (0 : ℝ) < 3)
    rw [hμ, Fintype.card_perm, Fintype.card_fin] at hb
    norm_num at hb
    exact hb
  have hbal_ne : balancedCharVec I ≠ 0 := fun h0 ↦ by
    have h1_mem : (1 : Equiv.Perm (Fin 3)) ∈ I := by decide
    have h01 := congrFun h0 1
    simp only [balancedCharVec_apply, charVec_apply, h1_mem, ↓reduceIte, hcardI,
      Fintype.card_perm, Fintype.card_fin, Pi.zero_apply] at h01
    norm_num at h01
  have hratio : (#I : ℝ) = (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) *
      (-weightedMinEigenvalue hW.1) / (3 - weightedMinEigenvalue hW.1) := by
    rw [hcardI, hμ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have heig : balancedCharVec I ∈ Module.End.eigenspace (Matrix.toLin' W) (-3) := by
    simpa [hμ] using
      mem_eigenspace_of_weighted_hoffman_eq hW hd (by rw [hμ]; norm_num) hI hratio
  exact ⟨⟨Equiv.swap 0 1, Equiv.swap 0 2, by decide⟩, hW, hd, hμ, hI, hindep, hbal_ne, heig⟩

end SimpleGraph
