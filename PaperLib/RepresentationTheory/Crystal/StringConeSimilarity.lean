module

public import PaperLib.RepresentationTheory.Crystal.DemazureStringPolytope
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NonSimplyLaced

import PaperLib.RepresentationTheory.Crystal.PathSimilarity
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Topology.Order.OrderClosed
import TauCeti.RepresentationTheory.LSPath.Integrality
import TauCeti.RepresentationTheory.LSPath.RootOperator

/-!
# Type B/C Similarity for String Cones, String Polytopes, and Demazure String Polytopes

For every rank `m : ℕ` and Bourbaki-indexed word `ω : List (Fin m)`, this module formalizes
the type `B_m` / `C_m` similarity rescaling of string coordinates due to Kashiwara (1996,
*Contemp. Math.* 194, 177--186) and Cho--Fujita--Lee (2025, *European J. Combin.* 126, 104126,
Theorem 3.2), together with its extension to highest-weight regions, string polytopes, and
Demazure string polytopes:

1. **Simple supports, word casts, and B/C similarity maps (`DemazureString.typeBSimpleSupport`,
   `typeCSimpleSupport`, `typeBWord`, `typeCWord`, `typeBWordCast`, `typeCWordCast`,
   `typeBToCWordEquiv`, `bcSimilarityFactor`, `bcSimilarityMap`, `bcSimilarityWordEquiv`,
   `bcSimilarityWeight`)**: Bourbaki simple-root words in the pinned simply connected root data of
   types `B_m` and `C_m`, coordinate identification maps, the similarity factors `d_i = 2` for
   `i + 1 < m` and `d_{m-1} = 1`, the diagonal linear equivalence `x_k ↦ d_{ω_k} x_k`, and the
   corresponding dominant-weight scaling `η_i ↦ d_i η_i`.
2. **Cartan rescaling and highest-weight regions
   (`DemazureString.cartan_typeC_eq_similarity_mul_typeB`,
   `bcSimilarityWordEquiv_image_highestWeightRegion`)**: showing that `a^C_{ij} d_j = d_i a^B_{ij}`
   and hence that `bcSimilarityWordEquiv m ω` carries the type `B_m` highest-weight region at `η`
   onto the type `C_m` highest-weight region at `bcSimilarityWeight m η`.
3. **String-cone similarity theorem (`DemazureString.bcSimilarityWordEquiv_image_stringCone`,
   `DemazureString.cfl25_stringCone_similarity_typeBC`) and polytope corollaries
   (`bcSimilarityWordEquiv_image_stringPolytope`,
   `bcSimilarityWordEquiv_image_demazureStringPolytope`,
   `bcSimilarityMap_image_demazureStringPolytope`)**: unconditional proof of the Cho--Fujita--Lee /
   Kashiwara `B_m`/`C_m` string-cone similarity theorem via paired LS-path crystal similarity
   embeddings (`B_m → C_m` with `d_i` and `C_m → B_m` with `e_i = 2 / d_i`), together with its
   consequences for string polytopes and Demazure string polytopes.
4. **Rank-one direct verification and rank-two sharpness
   (`DemazureString.cfl25_stringCone_similarity_rankOne`,
   `cfl25_stringCone_similarity_sharpness_rankTwo`)**: verifying the similarity identity in rank
   `1` directly and proving in rank `2` along `ω = [0, 1, 0, 1]` that the unscaled coordinate map
   fails to send the `B₂` string cone onto the `C₂` string cone.

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `DemazureString.typeBSimpleSupport`, `DemazureString.typeCSimpleSupport`,
  `DemazureString.typeBWord`, `DemazureString.typeCWord`: Bourbaki simple-root words in types
  `B_m` and `C_m`.
* `DemazureString.typeBWordCast`, `DemazureString.typeCWordCast`,
  `DemazureString.typeBToCWordEquiv`: coordinate linear equivalences between `Fin ω.length → ℝ` and
  `typeBWord` / `typeCWord` spaces.
* `DemazureString.bcSimilarityFactor`, `DemazureString.bcSimilarityMap`,
  `DemazureString.bcSimilarityWordEquiv`, `DemazureString.bcSimilarityWeight`: the `B/C` similarity
  scaling factors, linear equivalences, and weight-lattice homomorphism.
* `DemazureString.cartan_typeC_eq_similarity_mul_typeB`,
  `DemazureString.bcSimilarityWordEquiv_image_highestWeightRegion`: Cartan similarity identity and
  highest-weight region transport.
* `DemazureString.bcSimilarityWordEquiv_image_stringCone`,
  `DemazureString.cfl25_stringCone_similarity_typeBC`: Cho--Fujita--Lee / Kashiwara `B/C`
  string-cone similarity theorem (general word version and reduced-longest-word specialization).
* `DemazureString.bcSimilarityWordEquiv_image_stringPolytope`,
  `DemazureString.bcSimilarityWordEquiv_image_demazureStringPolytope`,
  `DemazureString.bcSimilarityMap_image_demazureStringPolytope`: transport of string polytopes and
  Demazure string polytopes.
* `DemazureString.cfl25_stringCone_similarity_rankOne`,
  `DemazureString.cfl25_stringCone_similarity_sharpness_rankTwo`: rank-one direct verification and
  rank-two sharpness counterexample.

## References

* Ghislain Fourier, *Makhlin polytopes are Demazure string polytopes*, arXiv:2608.23431 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open RootPairing TauCeti.DynkinType

namespace DemazureString

/-! ### Simple supports, word casts, and B/C similarity maps -/

section SimilarityMaps

/-- The `i`-th Bourbaki simple root in the pinned base support of simply connected type `B_m`. -/
def typeBSimpleSupport (m : ℕ) (i : Fin m) : (typeBSimplyConnectedBase m).support :=
  ⟨typeBSimpleIndex m i, mem_typeBSimplyConnectedBase_support.mpr (by
    rw [typeBSimpleIndex_val]
    exact i.isLt)⟩

/-- Definitional formula for `DemazureString.typeBSimpleSupport`. -/
theorem typeBSimpleSupport_def (m : ℕ) (i : Fin m) :
    typeBSimpleSupport m i =
      ⟨typeBSimpleIndex m i, mem_typeBSimplyConnectedBase_support.mpr (by
        rw [typeBSimpleIndex_val]
        exact i.isLt)⟩ := (rfl)

/-- Underlying root index of `DemazureString.typeBSimpleSupport`. -/
@[simp, grind =] theorem coe_typeBSimpleSupport (m : ℕ) (i : Fin m) :
    (typeBSimpleSupport m i : Fin (2 * m ^ 2)) = typeBSimpleIndex m i := (rfl)

/-- The `i`-th Bourbaki simple root in the pinned base support of simply connected type `C_m`. -/
def typeCSimpleSupport (m : ℕ) (i : Fin m) : (typeCSimplyConnectedBase m).support :=
  ⟨typeCSimpleIndex m i, mem_support_typeCSimplyConnectedBase.mpr (by
    rw [typeCSimpleIndex_val]
    exact i.isLt)⟩

/-- Definitional formula for `DemazureString.typeCSimpleSupport`. -/
theorem typeCSimpleSupport_def (m : ℕ) (i : Fin m) :
    typeCSimpleSupport m i =
      ⟨typeCSimpleIndex m i, mem_support_typeCSimplyConnectedBase.mpr (by
        rw [typeCSimpleIndex_val]
        exact i.isLt)⟩ := (rfl)

/-- Underlying root index of `DemazureString.typeCSimpleSupport`. -/
@[simp, grind =] theorem coe_typeCSimpleSupport (m : ℕ) (i : Fin m) :
    (typeCSimpleSupport m i : Fin (2 * m ^ 2)) = typeCSimpleIndex m i := (rfl)

/-- Word in the Bourbaki simple support of type `B_m` associated to `ω : List (Fin m)`. -/
def typeBWord (m : ℕ) (ω : List (Fin m)) : List (typeBSimplyConnectedBase m).support :=
  ω.map (typeBSimpleSupport m)

/-- Definitional map formula for `DemazureString.typeBWord`. -/
theorem typeBWord_def (m : ℕ) (ω : List (Fin m)) :
    typeBWord m ω = ω.map (typeBSimpleSupport m) := (rfl)

/-- `DemazureString.typeBWord` distributes over list concatenation. -/
theorem typeBWord_append (m : ℕ) (ω₁ ω₂ : List (Fin m)) :
    typeBWord m (ω₁ ++ ω₂) = typeBWord m ω₁ ++ typeBWord m ω₂ :=
  List.map_append

/-- The length of `typeBWord m ω` equals `ω.length`. -/
@[simp, grind =] theorem length_typeBWord (m : ℕ) (ω : List (Fin m)) :
    (typeBWord m ω).length = ω.length :=
  List.length_map _

/-- Indexing `typeBWord m ω` returns the corresponding `typeBSimpleSupport`. -/
@[simp, grind =] theorem getElem_typeBWord (m : ℕ) (ω : List (Fin m)) (k : ℕ)
    (hk : k < (typeBWord m ω).length) :
    (typeBWord m ω)[k] = typeBSimpleSupport m (ω[k]'(by simpa using hk)) := by
  simp [typeBWord_def]

/-- Word in the Bourbaki simple support of type `C_m` associated to `ω : List (Fin m)`. -/
def typeCWord (m : ℕ) (ω : List (Fin m)) : List (typeCSimplyConnectedBase m).support :=
  ω.map (typeCSimpleSupport m)

/-- Definitional map formula for `DemazureString.typeCWord`. -/
theorem typeCWord_def (m : ℕ) (ω : List (Fin m)) :
    typeCWord m ω = ω.map (typeCSimpleSupport m) := (rfl)

/-- `DemazureString.typeCWord` distributes over list concatenation. -/
theorem typeCWord_append (m : ℕ) (ω₁ ω₂ : List (Fin m)) :
    typeCWord m (ω₁ ++ ω₂) = typeCWord m ω₁ ++ typeCWord m ω₂ :=
  List.map_append

/-- The length of `typeCWord m ω` equals `ω.length`. -/
@[simp, grind =] theorem length_typeCWord (m : ℕ) (ω : List (Fin m)) :
    (typeCWord m ω).length = ω.length :=
  List.length_map _

/-- Indexing `typeCWord m ω` returns the corresponding `typeCSimpleSupport`. -/
@[simp, grind =] theorem getElem_typeCWord (m : ℕ) (ω : List (Fin m)) (k : ℕ)
    (hk : k < (typeCWord m ω).length) :
    (typeCWord m ω)[k] = typeCSimpleSupport m (ω[k]'(by simpa using hk)) := by
  simp [typeCWord_def]

/-- Linear coordinate reindexing from `Fin ω.length → ℝ` to `Fin (typeBWord m ω).length → ℝ`. -/
def typeBWordCast (m : ℕ) (ω : List (Fin m)) :
    (Fin ω.length → ℝ) ≃ₗ[ℝ] (Fin (typeBWord m ω).length → ℝ) where
  toFun x k := x (k.cast (length_typeBWord m ω))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y k := y (k.cast (length_typeBWord m ω).symm)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate evaluation of `DemazureString.typeBWordCast`. -/
@[simp, grind =] theorem typeBWordCast_apply (m : ℕ) (ω : List (Fin m))
    (x : Fin ω.length → ℝ) (k : Fin (typeBWord m ω).length) :
    typeBWordCast m ω x k = x (k.cast (length_typeBWord m ω)) := (rfl)

/-- Coordinate evaluation of `(DemazureString.typeBWordCast m ω).symm`. -/
@[simp, grind =] theorem typeBWordCast_symm_apply (m : ℕ) (ω : List (Fin m))
    (y : Fin (typeBWord m ω).length → ℝ) (k : Fin ω.length) :
    (typeBWordCast m ω).symm y k = y (k.cast (length_typeBWord m ω).symm) := (rfl)

/-- Linear coordinate reindexing from `Fin ω.length → ℝ` to `Fin (typeCWord m ω).length → ℝ`. -/
def typeCWordCast (m : ℕ) (ω : List (Fin m)) :
    (Fin ω.length → ℝ) ≃ₗ[ℝ] (Fin (typeCWord m ω).length → ℝ) where
  toFun x k := x (k.cast (length_typeCWord m ω))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y k := y (k.cast (length_typeCWord m ω).symm)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate evaluation of `DemazureString.typeCWordCast`. -/
@[simp, grind =] theorem typeCWordCast_apply (m : ℕ) (ω : List (Fin m))
    (x : Fin ω.length → ℝ) (k : Fin (typeCWord m ω).length) :
    typeCWordCast m ω x k = x (k.cast (length_typeCWord m ω)) := (rfl)

/-- Coordinate evaluation of `(DemazureString.typeCWordCast m ω).symm`. -/
@[simp, grind =] theorem typeCWordCast_symm_apply (m : ℕ) (ω : List (Fin m))
    (y : Fin (typeCWord m ω).length → ℝ) (k : Fin ω.length) :
    (typeCWordCast m ω).symm y k = y (k.cast (length_typeCWord m ω).symm) := (rfl)

/-- Unscaled linear coordinate equivalence between `typeBWord m ω` and `typeCWord m ω`. -/
def typeBToCWordEquiv (m : ℕ) (ω : List (Fin m)) :
    (Fin (typeBWord m ω).length → ℝ) ≃ₗ[ℝ] (Fin (typeCWord m ω).length → ℝ) :=
  (typeBWordCast m ω).symm.trans (typeCWordCast m ω)

/-- Definitional composition formula for `DemazureString.typeBToCWordEquiv`. -/
theorem typeBToCWordEquiv_def (m : ℕ) (ω : List (Fin m)) :
    typeBToCWordEquiv m ω = (typeBWordCast m ω).symm.trans (typeCWordCast m ω) := (rfl)

/-- Coordinate evaluation of `DemazureString.typeBToCWordEquiv`. -/
@[simp, grind =] theorem typeBToCWordEquiv_apply (m : ℕ) (ω : List (Fin m))
    (x : Fin (typeBWord m ω).length → ℝ) (k : Fin (typeCWord m ω).length) :
    typeBToCWordEquiv m ω x k =
      x (k.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm)) := (rfl)

/-- Coordinate evaluation of `(DemazureString.typeBToCWordEquiv m ω).symm`. -/
@[simp, grind =] theorem typeBToCWordEquiv_symm_apply (m : ℕ) (ω : List (Fin m))
    (y : Fin (typeCWord m ω).length → ℝ) (k : Fin (typeBWord m ω).length) :
    (typeBToCWordEquiv m ω).symm y k =
      y (k.cast ((length_typeBWord m ω).trans (length_typeCWord m ω).symm)) := (rfl)

/-- Type `B_m`/`C_m` similarity scaling factor: `2` at nodes `0, …, m - 2` and `1` at the last node
`m - 1`. -/
def bcSimilarityFactor (m : ℕ) (i : Fin m) : ℕ :=
  if (i : ℕ) + 1 < m then 2 else 1

/-- Definitional formula for `DemazureString.bcSimilarityFactor`. -/
theorem bcSimilarityFactor_def (m : ℕ) (i : Fin m) :
    bcSimilarityFactor m i = if (i : ℕ) + 1 < m then 2 else 1 := (rfl)

/-- For every non-final Bourbaki node `i` (`i + 1 < m`), `bcSimilarityFactor m i = 2`. -/
@[simp, grind =] theorem bcSimilarityFactor_of_lt {m : ℕ} {i : Fin m} (hi : (i : ℕ) + 1 < m) :
    bcSimilarityFactor m i = 2 := by
  simp [bcSimilarityFactor_def, hi]

/-- At the last Bourbaki node `i` (`i + 1 = m`), `bcSimilarityFactor m i = 1`. -/
@[simp, grind =] theorem bcSimilarityFactor_last {m : ℕ} {i : Fin m} (hi : (i : ℕ) + 1 = m) :
    bcSimilarityFactor m i = 1 := by
  simp [bcSimilarityFactor_def, hi]

/-- Every type `B/C` similarity factor is strictly positive. -/
theorem bcSimilarityFactor_pos (m : ℕ) (i : Fin m) : 0 < bcSimilarityFactor m i := by
  dsimp only [bcSimilarityFactor]
  split_ifs <;> omega

/-- Diagonal `B/C` similarity linear automorphism on `Fin ω.length → ℝ`, scaling coordinate `k` by
`bcSimilarityFactor m ω[k]`. -/
noncomputable def bcSimilarityMap (m : ℕ) (ω : List (Fin m)) :
    (Fin ω.length → ℝ) ≃ₗ[ℝ] (Fin ω.length → ℝ) where
  toFun x k := (bcSimilarityFactor m ω[k] : ℝ) * x k
  map_add' x y := by
    ext k
    simp only [Pi.add_apply]
    ring
  map_smul' r x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  invFun y k := y k / (bcSimilarityFactor m ω[k] : ℝ)
  left_inv x := by
    ext k
    have hpos : (bcSimilarityFactor m ω[k] : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (bcSimilarityFactor_pos m ω[k]).ne'
    exact mul_div_cancel_left₀ _ hpos
  right_inv y := by
    ext k
    have hpos : (bcSimilarityFactor m ω[k] : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (bcSimilarityFactor_pos m ω[k]).ne'
    exact mul_div_cancel₀ _ hpos

/-- Coordinate evaluation of `DemazureString.bcSimilarityMap`. -/
@[simp, grind =] theorem bcSimilarityMap_apply (m : ℕ) (ω : List (Fin m))
    (x : Fin ω.length → ℝ) (k : Fin ω.length) :
    bcSimilarityMap m ω x k = (bcSimilarityFactor m ω[k.val] : ℝ) * x k := (rfl)

/-- Coordinate evaluation of `(DemazureString.bcSimilarityMap m ω).symm`. -/
@[simp, grind =] theorem bcSimilarityMap_symm_apply (m : ℕ) (ω : List (Fin m))
    (y : Fin ω.length → ℝ) (k : Fin ω.length) :
    (bcSimilarityMap m ω).symm y k = y k / (bcSimilarityFactor m ω[k.val] : ℝ) := (rfl)

/-- `DemazureString.bcSimilarityMap m ω` is continuous in the product topology. -/
theorem continuous_bcSimilarityMap (m : ℕ) (ω : List (Fin m)) :
    Continuous (bcSimilarityMap m ω) :=
  continuous_pi fun k ↦ continuous_const.mul (continuous_apply k)

/-- Type `B/C` similarity linear equivalence transported between `typeBWord m ω` and
`typeCWord m ω` string-coordinate spaces. -/
noncomputable def bcSimilarityWordEquiv (m : ℕ) (ω : List (Fin m)) :
    (Fin (typeBWord m ω).length → ℝ) ≃ₗ[ℝ] (Fin (typeCWord m ω).length → ℝ) :=
  (typeBWordCast m ω).symm.trans ((bcSimilarityMap m ω).trans (typeCWordCast m ω))

/-- Definitional composition formula for `DemazureString.bcSimilarityWordEquiv`. -/
theorem bcSimilarityWordEquiv_def (m : ℕ) (ω : List (Fin m)) :
    bcSimilarityWordEquiv m ω =
      (typeBWordCast m ω).symm.trans ((bcSimilarityMap m ω).trans (typeCWordCast m ω)) := (rfl)

/-- Coordinate evaluation of `DemazureString.bcSimilarityWordEquiv`. -/
@[simp, grind =] theorem bcSimilarityWordEquiv_apply (m : ℕ) (ω : List (Fin m))
    (x : Fin (typeBWord m ω).length → ℝ) (k : Fin (typeCWord m ω).length) :
    bcSimilarityWordEquiv m ω x k =
      (bcSimilarityFactor m (ω[k.val]'(by rw [← length_typeCWord m ω]; exact k.isLt)) : ℝ) *
        x (k.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm)) := (rfl)

/-- Coordinate evaluation of `(DemazureString.bcSimilarityWordEquiv m ω).symm`. -/
@[simp, grind =] theorem bcSimilarityWordEquiv_symm_apply (m : ℕ) (ω : List (Fin m))
    (y : Fin (typeCWord m ω).length → ℝ) (k : Fin (typeBWord m ω).length) :
    (bcSimilarityWordEquiv m ω).symm y k =
      y (k.cast ((length_typeBWord m ω).trans (length_typeCWord m ω).symm)) /
        (bcSimilarityFactor m (ω[k.val]'(by rw [← length_typeBWord m ω]; exact k.isLt)) : ℝ) :=
  (rfl)

/-- `DemazureString.bcSimilarityWordEquiv m ω` is continuous in the product topology. -/
theorem continuous_bcSimilarityWordEquiv (m : ℕ) (ω : List (Fin m)) :
    Continuous (bcSimilarityWordEquiv m ω) :=
  continuous_pi fun _k ↦ continuous_const.mul (continuous_apply _)

/-- `DemazureString.bcSimilarityWordEquiv` commutes with zero-padding along `ω ++ tail`. -/
theorem bcSimilarityWordEquiv_padZero (m : ℕ) (ω tail : List (Fin m))
    (x : Fin (typeBWord m ω).length → ℝ) :
    bcSimilarityWordEquiv m (ω ++ tail)
        (fun k : Fin (typeBWord m (ω ++ tail)).length ↦
          if hk : (k : ℕ) < (typeBWord m ω).length then x ⟨k, hk⟩ else 0) =
      fun k : Fin (typeCWord m (ω ++ tail)).length ↦
        if hk : (k : ℕ) < (typeCWord m ω).length then
          bcSimilarityWordEquiv m ω x ⟨k, hk⟩
        else 0 := by
  ext k
  have hlenB : (typeBWord m ω).length = ω.length := length_typeBWord m ω
  have hlenC : (typeCWord m ω).length = ω.length := length_typeCWord m ω
  rw [bcSimilarityWordEquiv_apply]
  simp only [Fin.val_cast]
  by_cases hk : (k : ℕ) < (typeCWord m ω).length
  · have hkB : (k : ℕ) < (typeBWord m ω).length := by omega
    have hkω : (k : ℕ) < ω.length := by omega
    rw [dite_eq_left hk, dite_eq_left hkB, bcSimilarityWordEquiv_apply]
    simp only [List.getElem_append_left hkω]
    rfl
  · have hkB : ¬ (k : ℕ) < (typeBWord m ω).length := by omega
    rw [dite_eq_right hk, dite_eq_right hkB, mul_zero]

/-- Weight-lattice scaling homomorphism `η_i ↦ d_i η_i` matching the `B_m`/`C_m` similarity. -/
def bcSimilarityWeight (m : ℕ) : (Fin m → ℤ) →+ (Fin m → ℤ) where
  toFun η i := (bcSimilarityFactor m i : ℤ) * η i
  map_zero' := by
    ext i
    simp
  map_add' η₁ η₂ := by
    ext i
    simp only [Pi.add_apply]
    ring

/-- Definitional formula for `DemazureString.bcSimilarityWeight`. -/
theorem bcSimilarityWeight_def (m : ℕ) (η : Fin m → ℤ) :
    bcSimilarityWeight m η = fun i ↦ (bcSimilarityFactor m i : ℤ) * η i := (rfl)

/-- Coordinate evaluation of `DemazureString.bcSimilarityWeight`. -/
@[simp, grind =] theorem bcSimilarityWeight_apply (m : ℕ) (η : Fin m → ℤ) (i : Fin m) :
    bcSimilarityWeight m η i = (bcSimilarityFactor m i : ℤ) * η i := (rfl)

/-- `DemazureString.bcSimilarityWeight` preserves the dominant chamber from type `B_m` to type
`C_m`. -/
theorem bcSimilarityWeight_mem_dominantChamber {m : ℕ} {η : Fin m → ℤ}
    (hη : η ∈ (typeBSimplyConnectedRootDatum m).dominantChamber (typeBSimplyConnectedBase m)) :
    bcSimilarityWeight m η ∈
      (typeCSimplyConnectedRootDatum m).dominantChamber (typeCSimplyConnectedBase m) := by
  rw [mem_dominantChamber] at hη ⊢
  intro r hr
  have hrlt : (r : ℕ) < m := mem_support_typeCSimplyConnectedBase.mp hr
  let i : Fin m := ⟨r, hrlt⟩
  have hrC : r = typeCSimpleIndex m i := Fin.ext (by simp [i, typeCSimpleIndex_val])
  have hrB : typeBSimpleIndex m i ∈ (typeBSimplyConnectedBase m).support :=
    mem_typeBSimplyConnectedBase_support.mpr (by rw [typeBSimpleIndex_val]; exact i.isLt)
  have hηi : 0 ≤ η i := by
    have hB := hη (typeBSimpleIndex m i) hrB
    rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
      coroot_typeBSimpleIndex, dotProduct_single, mul_one] at hB
    exact hB
  rw [hrC, LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum,
    coroot_typeCSimpleIndex, dotProduct_single, mul_one, bcSimilarityWeight_apply]
  exact mul_nonneg (Int.natCast_nonneg _) hηi

end SimilarityMaps

/-! ### Cartan rescaling and highest-weight region transport -/

section CartanAndHighestWeight

/-- **Cartan similarity identity**: for all Bourbaki nodes `i, j : Fin m`, the `B/C` similarity
factors satisfy `a^C_{ij} d_j = d_i a^B_{ij}`, where `a_{ij} = ⟨α_j, α_i^∨⟩`. -/
theorem cartan_typeC_eq_similarity_mul_typeB (m : ℕ) (i j : Fin m) :
    (typeCSimplyConnectedRootDatum m).coroot' (typeCSimpleIndex m i)
        ((typeCSimplyConnectedRootDatum m).root (typeCSimpleIndex m j)) *
      (bcSimilarityFactor m j : ℤ) =
    (bcSimilarityFactor m i : ℤ) *
      (typeBSimplyConnectedRootDatum m).coroot' (typeBSimpleIndex m i)
        ((typeBSimplyConnectedRootDatum m).root (typeBSimpleIndex m j)) := by
  rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum,
    root_typeCSimpleIndex, coroot_typeCSimpleIndex, dotProduct_single, mul_one]
  rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
    root_typeBSimpleIndex, coroot_typeBSimpleIndex, dotProduct_single, mul_one]
  have hi := i.isLt
  have hj := j.isLt
  simp only [CartanMatrix.C, CartanMatrix.B, Matrix.of_apply, bcSimilarityFactor, Fin.ext_iff]
  split_ifs <;> omega

/-- `DemazureString.bcSimilarityWordEquiv m ω` carries the type `B_m` highest-weight region at
`η` onto the type `C_m` highest-weight region at `bcSimilarityWeight m η`. -/
theorem bcSimilarityWordEquiv_image_highestWeightRegion (m : ℕ) (ω : List (Fin m))
    (η : Fin m → ℤ) :
    bcSimilarityWordEquiv m ω ''
        highestWeightRegion (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
          (typeBWord m ω) η =
      highestWeightRegion (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
        (typeCWord m ω) (bcSimilarityWeight m η) := by
  have hiff (x : Fin (typeBWord m ω).length → ℝ) :
      bcSimilarityWordEquiv m ω x ∈
          highestWeightRegion (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
            (typeCWord m ω) (bcSimilarityWeight m η) ↔
        x ∈ highestWeightRegion (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
          (typeBWord m ω) η := by
    simp only [mem_highestWeightRegion_iff, bcSimilarityWordEquiv_apply]
    have hstep (k : Fin (typeCWord m ω).length) :
        let kB : Fin (typeBWord m ω).length :=
          k.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm)
        let i₀ : Fin m := ω[k.val]'(by rw [← length_typeCWord m ω]; exact k.isLt)
        let d : ℝ := (bcSimilarityFactor m i₀ : ℝ)
        (d * x kB ≤
          ((typeCSimplyConnectedRootDatum m).coroot'
            ((typeCWord m ω)[k] : Fin (2 * m ^ 2)) (bcSimilarityWeight m η) : ℝ) -
          ∑ j ∈ Finset.univ.filter (k < ·),
            ((typeCSimplyConnectedRootDatum m).coroot'
              ((typeCWord m ω)[k] : Fin (2 * m ^ 2))
              ((typeCSimplyConnectedRootDatum m).root
                ((typeCWord m ω)[j] : Fin (2 * m ^ 2))) : ℝ) *
            ((bcSimilarityFactor m
                (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt)) : ℝ) *
              x (j.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm)))) ↔
        (x kB ≤
          ((typeBSimplyConnectedRootDatum m).coroot'
            ((typeBWord m ω)[kB] : Fin (2 * m ^ 2)) η : ℝ) -
          ∑ j ∈ Finset.univ.filter (kB < ·),
            ((typeBSimplyConnectedRootDatum m).coroot'
              ((typeBWord m ω)[kB] : Fin (2 * m ^ 2))
              ((typeBSimplyConnectedRootDatum m).root
                ((typeBWord m ω)[j] : Fin (2 * m ^ 2))) : ℝ) * x j) := by
      intro kB i₀ d
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (bcSimilarityFactor_pos m i₀)
      have hcor_η :
          ((typeCSimplyConnectedRootDatum m).coroot'
            ((typeCWord m ω)[k] : Fin (2 * m ^ 2)) (bcSimilarityWeight m η) : ℝ) =
          d * ((typeBSimplyConnectedRootDatum m).coroot'
            ((typeBWord m ω)[kB] : Fin (2 * m ^ 2)) η : ℝ) := by
        simp only [Fin.getElem_fin, getElem_typeCWord, coe_typeCSimpleSupport,
          getElem_typeBWord, coe_typeBSimpleSupport]
        rw [LinearMap.flip_apply, LinearMap.flip_apply,
          toLinearMap_typeCSimplyConnectedRootDatum, toLinearMap_typeBSimplyConnectedRootDatum,
          coroot_typeCSimpleIndex, coroot_typeBSimpleIndex, dotProduct_single, dotProduct_single,
          mul_one, mul_one, bcSimilarityWeight_apply]
        push_cast
        rfl
      let e : Fin (typeBWord m ω).length ≃ Fin (typeCWord m ω).length :=
        { toFun := fun j ↦ j.cast ((length_typeBWord m ω).trans (length_typeCWord m ω).symm)
          invFun := fun j ↦ j.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsum :
          ∑ j ∈ Finset.univ.filter (k < ·),
            ((typeCSimplyConnectedRootDatum m).coroot'
              ((typeCWord m ω)[k] : Fin (2 * m ^ 2))
              ((typeCSimplyConnectedRootDatum m).root
                ((typeCWord m ω)[j] : Fin (2 * m ^ 2))) : ℝ) *
            ((bcSimilarityFactor m
                (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt)) : ℝ) *
              x (j.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm))) =
          d * ∑ j ∈ Finset.univ.filter (kB < ·),
            ((typeBSimplyConnectedRootDatum m).coroot'
              ((typeBWord m ω)[kB] : Fin (2 * m ^ 2))
              ((typeBSimplyConnectedRootDatum m).root
                ((typeBWord m ω)[j] : Fin (2 * m ^ 2))) : ℝ) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_equiv e.symm (by
          intro j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Fin.lt_def]
          rfl) fun j _ ↦ ?_
        simp only [Fin.getElem_fin, getElem_typeCWord, coe_typeCSimpleSupport,
          getElem_typeBWord, coe_typeBSimpleSupport, e, Equiv.coe_fn_symm_mk, Fin.val_cast]
        have hcart :
            ((typeCSimplyConnectedRootDatum m).coroot' (typeCSimpleIndex m i₀)
              ((typeCSimplyConnectedRootDatum m).root
                (typeCSimpleIndex m (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt)))) :
                    ℝ) *
              (bcSimilarityFactor m
                (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt)) : ℝ) =
            d * ((typeBSimplyConnectedRootDatum m).coroot' (typeBSimpleIndex m i₀)
              ((typeBSimplyConnectedRootDatum m).root
                (typeBSimpleIndex m
                  (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt)))) : ℝ) := by
          dsimp only [d]
          exact_mod_cast cartan_typeC_eq_similarity_mul_typeB m i₀
            (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt))
        calc
          _ = (((typeCSimplyConnectedRootDatum m).coroot' (typeCSimpleIndex m i₀)
                ((typeCSimplyConnectedRootDatum m).root
                  (typeCSimpleIndex m (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt))))
                      : ℝ) *
                (bcSimilarityFactor m
                  (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt)) : ℝ)) *
                x (j.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm)) := by ring
          _ = (d * ((typeBSimplyConnectedRootDatum m).coroot' (typeBSimpleIndex m i₀)
                ((typeBSimplyConnectedRootDatum m).root
                  (typeBSimpleIndex m (ω[j.val]'(by rw [← length_typeCWord m ω]; exact j.isLt))))
                      : ℝ)) *
                x (j.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm)) := by
            rw [hcart]
          _ = _ := by
            dsimp only [i₀, kB]
            simp only [Fin.val_cast]
            ring
      rw [hcor_η, hsum, ← mul_sub]
      exact mul_le_mul_iff_right₀ hdpos
    constructor
    · intro h kB
      let k : Fin (typeCWord m ω).length :=
        kB.cast ((length_typeBWord m ω).trans (length_typeCWord m ω).symm)
      exact (hstep k).mp (h k)
    · intro h k
      exact (hstep k).mpr (h _)
  ext y
  rw [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).mpr hx
  · intro hy
    refine ⟨(bcSimilarityWordEquiv m ω).symm y, ?_, (bcSimilarityWordEquiv m ω).apply_symm_apply y⟩
    exact (hiff _).mp (by simpa only [LinearEquiv.apply_symm_apply] using hy)

end CartanAndHighestWeight

/-! ### Cho--Fujita--Lee / Kashiwara B/C string-cone similarity and polytope corollaries -/

section SimilarityTheorem

private def cbSimilarityFactor (m : ℕ) (i : Fin m) : ℕ :=
  if (i : ℕ) + 1 < m then 1 else 2

private theorem cbSimilarityFactor_pos (m : ℕ) (i : Fin m) : 0 < cbSimilarityFactor m i := by
  dsimp only [cbSimilarityFactor]; split_ifs <;> omega

private theorem bcSimilarityFactor_mul_cbSimilarityFactor (m : ℕ) (i : Fin m) :
    bcSimilarityFactor m i * cbSimilarityFactor m i = 2 := by
  dsimp only [bcSimilarityFactor, cbSimilarityFactor]; split_ifs <;> decide

private def bcSimilarityWeightLin (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  (bcSimilarityWeight m).toIntLinearMap

private def cbSimilarityWeightLin (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) where
  toFun η i := (cbSimilarityFactor m i : ℤ) * η i
  map_add' _ _ := by ext i; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def typeBToCSimpleSupport (m : ℕ) (s : (typeBSimplyConnectedBase m).support) :
    (typeCSimplyConnectedBase m).support :=
  typeCSimpleSupport m ⟨s.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩

private def typeCToBSimpleSupport (m : ℕ) (s : (typeCSimplyConnectedBase m).support) :
    (typeBSimplyConnectedBase m).support :=
  typeBSimpleSupport m ⟨s.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩

private theorem map_typeBToCSimpleSupport_typeBWord (m : ℕ) (ω : List (Fin m)) :
    (typeBWord m ω).map (typeBToCSimpleSupport m) = typeCWord m ω := by
  rw [typeBWord_def, typeCWord_def, List.map_map]
  refine List.map_congr_left fun i _ ↦ Subtype.ext (Fin.ext ?_)
  simp [typeBToCSimpleSupport, typeCSimpleIndex_val, typeBSimpleIndex_val]

private theorem map_typeCToBSimpleSupport_typeCWord (m : ℕ) (ω : List (Fin m)) :
    (typeCWord m ω).map (typeCToBSimpleSupport m) = typeBWord m ω := by
  rw [typeBWord_def, typeCWord_def, List.map_map]
  refine List.map_congr_left fun i _ ↦ Subtype.ext (Fin.ext ?_)
  simp [typeCToBSimpleSupport, typeBSimpleIndex_val, typeCSimpleIndex_val]

private theorem bcSimilarityWeightLin_root (m : ℕ) (s : (typeBSimplyConnectedBase m).support) :
    bcSimilarityWeightLin m ((typeBSimplyConnectedRootDatum m).root s) =
      (bcSimilarityFactor m ⟨s.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩ : ℤ) •
        (typeCSimplyConnectedRootDatum m).root (typeBToCSimpleSupport m s) := by
  let j : Fin m := ⟨s.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩
  ext i
  have hcart := cartan_typeC_eq_similarity_mul_typeB m i j
  rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum, coroot_typeCSimpleIndex,
    dotProduct_single, mul_one, LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
    coroot_typeBSimpleIndex, dotProduct_single, mul_one] at hcart
  change (bcSimilarityFactor m i : ℤ) * (typeBSimplyConnectedRootDatum m).root s i =
    (bcSimilarityFactor m j : ℤ) * (typeCSimplyConnectedRootDatum m).root (typeCSimpleIndex m j) i
  rw [show (s : Fin (2 * m ^ 2)) = typeBSimpleIndex m j from
    Fin.ext (by simp [j, typeBSimpleIndex_val])]; linarith

private theorem coroot'_bcSimilarityWeightLin (m : ℕ) (s : (typeBSimplyConnectedBase m).support)
    (x : Fin m → ℤ) :
    (typeCSimplyConnectedRootDatum m).coroot' (typeBToCSimpleSupport m s)
        (bcSimilarityWeightLin m x) =
      (bcSimilarityFactor m ⟨s.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩ : ℤ) *
        (typeBSimplyConnectedRootDatum m).coroot' s x := by
  let i : Fin m := ⟨s.val, mem_typeBSimplyConnectedBase_support.mp s.property⟩
  have hB : (typeBSimplyConnectedRootDatum m).coroot' s x = x i := by
    rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
      show (s : Fin (2 * m ^ 2)) = typeBSimpleIndex m i from
        Fin.ext (by simp [i, typeBSimpleIndex_val]),
      coroot_typeBSimpleIndex, dotProduct_single, mul_one]
  have hC : (typeCSimplyConnectedRootDatum m).coroot' (typeBToCSimpleSupport m s)
      (bcSimilarityWeightLin m x) = (bcSimilarityFactor m i : ℤ) * x i := by
    rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum]
    change bcSimilarityWeightLin m x ⬝ᵥ
      (typeCSimplyConnectedRootDatum m).coroot (typeCSimpleIndex m i) = _
    rw [coroot_typeCSimpleIndex, dotProduct_single, mul_one]; rfl
  rw [hB, hC]

private theorem cbSimilarityWeightLin_root (m : ℕ) (s : (typeCSimplyConnectedBase m).support) :
    cbSimilarityWeightLin m ((typeCSimplyConnectedRootDatum m).root s) =
      (cbSimilarityFactor m ⟨s.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩ : ℤ) •
        (typeBSimplyConnectedRootDatum m).root (typeCToBSimpleSupport m s) := by
  let j : Fin m := ⟨s.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩
  ext i
  have hcart := cartan_typeC_eq_similarity_mul_typeB m i j
  rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum, coroot_typeCSimpleIndex,
    dotProduct_single, mul_one, LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
    coroot_typeBSimpleIndex, dotProduct_single, mul_one] at hcart
  change (cbSimilarityFactor m i : ℤ) * (typeCSimplyConnectedRootDatum m).root s i =
    (cbSimilarityFactor m j : ℤ) * (typeBSimplyConnectedRootDatum m).root (typeBSimpleIndex m j) i
  rw [show (s : Fin (2 * m ^ 2)) = typeCSimpleIndex m j from
    Fin.ext (by simp [j, typeCSimpleIndex_val])]
  have hdi : (bcSimilarityFactor m i : ℤ) * (cbSimilarityFactor m i : ℤ) = 2 := by
    exact_mod_cast bcSimilarityFactor_mul_cbSimilarityFactor m i
  have hdj : (bcSimilarityFactor m j : ℤ) * (cbSimilarityFactor m j : ℤ) = 2 := by
    exact_mod_cast bcSimilarityFactor_mul_cbSimilarityFactor m j
  have h2 : (2 : ℤ) * ((cbSimilarityFactor m i : ℤ) *
        (typeCSimplyConnectedRootDatum m).root (typeCSimpleIndex m j) i) =
      (2 : ℤ) * ((cbSimilarityFactor m j : ℤ) *
        (typeBSimplyConnectedRootDatum m).root (typeBSimpleIndex m j) i) := by
    calc _ = (cbSimilarityFactor m i : ℤ) * (cbSimilarityFactor m j : ℤ) *
            ((typeCSimplyConnectedRootDatum m).root (typeCSimpleIndex m j) i *
              (bcSimilarityFactor m j : ℤ)) := by rw [← hdj]; ring
      _ = ((bcSimilarityFactor m i : ℤ) * (cbSimilarityFactor m i : ℤ)) *
            ((cbSimilarityFactor m j : ℤ) *
              (typeBSimplyConnectedRootDatum m).root (typeBSimpleIndex m j) i) := by
            rw [hcart]; ring
      _ = _ := by rw [hdi]
  omega

private theorem coroot'_cbSimilarityWeightLin (m : ℕ) (s : (typeCSimplyConnectedBase m).support)
    (x : Fin m → ℤ) :
    (typeBSimplyConnectedRootDatum m).coroot' (typeCToBSimpleSupport m s)
        (cbSimilarityWeightLin m x) =
      (cbSimilarityFactor m ⟨s.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩ : ℤ) *
        (typeCSimplyConnectedRootDatum m).coroot' s x := by
  let i : Fin m := ⟨s.val, mem_support_typeCSimplyConnectedBase.mp s.property⟩
  have hC : (typeCSimplyConnectedRootDatum m).coroot' s x = x i := by
    rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum,
      show (s : Fin (2 * m ^ 2)) = typeCSimpleIndex m i from
        Fin.ext (by simp [i, typeCSimpleIndex_val]),
      coroot_typeCSimpleIndex, dotProduct_single, mul_one]
  have hB : (typeBSimplyConnectedRootDatum m).coroot' (typeCToBSimpleSupport m s)
      (cbSimilarityWeightLin m x) = (cbSimilarityFactor m i : ℤ) * x i := by
    rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum]
    change cbSimilarityWeightLin m x ⬝ᵥ
      (typeBSimplyConnectedRootDatum m).coroot (typeBSimpleIndex m i) = _
    rw [coroot_typeBSimpleIndex, dotProduct_single, mul_one]; rfl
  rw [hC, hB]

private theorem cbSimilarityWeightLin_mem_dominantChamber {m : ℕ} {η : Fin m → ℤ}
    (hη : η ∈ (typeCSimplyConnectedRootDatum m).dominantChamber (typeCSimplyConnectedBase m)) :
    cbSimilarityWeightLin m η ∈
      (typeBSimplyConnectedRootDatum m).dominantChamber (typeBSimplyConnectedBase m) := by
  rw [mem_dominantChamber] at hη ⊢
  intro r hr
  let i : Fin m := ⟨r, mem_typeBSimplyConnectedBase_support.mp hr⟩
  have hηi : 0 ≤ η i := by
    have hC := hη (typeCSimpleIndex m i)
      (mem_support_typeCSimplyConnectedBase.mpr (by rw [typeCSimpleIndex_val]; exact i.isLt))
    rwa [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum,
      coroot_typeCSimpleIndex, dotProduct_single, mul_one] at hC
  rw [show r = typeBSimpleIndex m i from Fin.ext (by simp [i, typeBSimpleIndex_val]),
    LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum, coroot_typeBSimpleIndex,
    dotProduct_single, mul_one]
  exact mul_nonneg (Int.natCast_nonneg _) hηi

private theorem mem_stringCone_cast {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base}
    {l₁ l₂ : List b.support} (hl : l₁ = l₂) {x : Fin l₁.length → ℝ} :
    (fun k : Fin l₂.length ↦ x (k.cast (congrArg List.length hl).symm)) ∈ stringCone P b l₂ ↔
      x ∈ stringCone P b l₁ := by
  subst hl; rfl

/-- **General type `B/C` string-cone similarity theorem**: for every rank `m` and every
Bourbaki-indexed word `ω : List (Fin m)`, the diagonal similarity map `bcSimilarityWordEquiv m ω`
sends the type `B_m` string cone along `typeBWord m ω` onto the type `C_m` string cone along
`typeCWord m ω`. -/
theorem bcSimilarityWordEquiv_image_stringCone (m : ℕ) (ω : List (Fin m)) :
    bcSimilarityWordEquiv m ω ''
      stringCone (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m) (typeBWord m ω) =
      stringCone (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
        (typeCWord m ω) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hsub := PaperLib.DemazureString.scaled_image_stringCone_subset_of_similarity
      (P₁ := typeBSimplyConnectedRootDatum m) (b₁ := typeBSimplyConnectedBase m)
      (P₂ := typeCSimplyConnectedRootDatum m) (b₂ := typeCSimplyConnectedBase m)
      (σ := typeBToCSimpleSupport m)
      (d := fun s ↦ bcSimilarityFactor m ⟨s.val, mem_typeBSimplyConnectedBase_support.mp
          s.property⟩)
      (θ := bcSimilarityWeightLin m) (fun _ ↦ bcSimilarityFactor_pos m _)
      (bcSimilarityWeightLin_root m) (coroot'_bcSimilarityWeightLin m)
      (fun _ hη ↦ bcSimilarityWeight_mem_dominantChamber hη) (typeBWord m ω)
    have hcast := (mem_stringCone_cast (map_typeBToCSimpleSupport_typeBWord m ω)).mpr
      (hsub ⟨x, hx, rfl⟩)
    convert hcast using 1; ext k; rw [bcSimilarityWordEquiv_apply]
    simp only [Fin.val_cast, getElem_typeBWord, coe_typeBSimpleSupport, typeBSimpleIndex_val]; rfl
  · intro y hy
    have hsub := PaperLib.DemazureString.scaled_image_stringCone_subset_of_similarity
      (P₁ := typeCSimplyConnectedRootDatum m) (b₁ := typeCSimplyConnectedBase m)
      (P₂ := typeBSimplyConnectedRootDatum m) (b₂ := typeBSimplyConnectedBase m)
      (σ := typeCToBSimpleSupport m)
      (d := fun s ↦ cbSimilarityFactor m ⟨s.val, mem_support_typeCSimplyConnectedBase.mp
          s.property⟩)
      (θ := cbSimilarityWeightLin m) (fun _ ↦ cbSimilarityFactor_pos m _)
      (cbSimilarityWeightLin_root m) (coroot'_cbSimilarityWeightLin m)
      (fun _ hη ↦ cbSimilarityWeightLin_mem_dominantChamber hη) (typeCWord m ω)
    let uB : Fin (typeBWord m ω).length → ℝ := fun k ↦
      (cbSimilarityFactor m (ω[k.val]'(by rw [← length_typeBWord m ω]; exact k.isLt)) : ℝ) *
        y (k.cast ((length_typeBWord m ω).trans (length_typeCWord m ω).symm))
    have huB : uB ∈ stringCone (typeBSimplyConnectedRootDatum m)
        (typeBSimplyConnectedBase m) (typeBWord m ω) := by
      have hcast := (mem_stringCone_cast (map_typeCToBSimpleSupport_typeCWord m ω)).mpr
        (hsub ⟨y, hy, rfl⟩)
      convert hcast using 1; ext k
      simp only [uB, Fin.val_cast, getElem_typeCWord, coe_typeCSimpleSupport, typeCSimpleIndex_val]
      rfl
    refine ⟨(1 / 2 : ℝ) • uB, smul_mem_stringCone _ _ (by norm_num) huB, ?_⟩
    ext k; rw [bcSimilarityWordEquiv_apply]
    simp only [Pi.smul_apply, smul_eq_mul, uB, Fin.val_cast]
    let j : Fin m := ω[k.val]'(by rw [← length_typeCWord m ω]; exact k.isLt)
    have hprod : (bcSimilarityFactor m j : ℝ) * (cbSimilarityFactor m j : ℝ) = 2 := by
      exact_mod_cast bcSimilarityFactor_mul_cbSimilarityFactor m j
    have hyk : y ((k.cast ((length_typeCWord m ω).trans (length_typeBWord m ω).symm)).cast
        ((length_typeBWord m ω).trans (length_typeCWord m ω).symm)) = y k := by congr 1
    rw [hyk]
    change (bcSimilarityFactor m j : ℝ) * ((1 / 2 : ℝ) * ((cbSimilarityFactor m j : ℝ) * y k)) = y k
    calc _ = (1 / 2 : ℝ) * ((bcSimilarityFactor m j : ℝ) * (cbSimilarityFactor m j : ℝ)) * y k := by
          ring
      _ = (1 / 2 : ℝ) * 2 * y k := by rw [hprod]
      _ = y k := by ring

/-- **Type `B/C` string-cone similarity theorem** (Cho--Fujita--Lee 2025, *European J. Combin.*
126, 104126, Theorem 3.2; Kashiwara 1996, *Contemp. Math.* 194, 177--186): for every rank `m` and
every reduced word `ω` of the longest Weyl element in type `B_m`, the diagonal similarity map
`bcSimilarityWordEquiv m ω` sends the type `B_m` string cone along `typeBWord m ω` onto the type
`C_m` string cone along `typeCWord m ω`. -/
theorem cfl25_stringCone_similarity_typeBC (m : ℕ) (ω : List (Fin m))
    (_hred : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).IsReduced (typeBWord m ω))
    (_hlong : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m ω) =
        PaperLib.LSPath.longestWeyl (typeBSimplyConnectedRootDatum m)
          (typeBSimplyConnectedBase m)) :
    bcSimilarityWordEquiv m ω ''
      stringCone (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m) (typeBWord m ω) =
      stringCone (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m) (typeCWord m ω) :=
  bcSimilarityWordEquiv_image_stringCone m ω

/-- Transport of string polytopes under `DemazureString.bcSimilarityWordEquiv` for any reduced word
of the longest Weyl element. -/
theorem bcSimilarityWordEquiv_image_stringPolytope (m : ℕ)
    (ω : List (Fin m))
    (hred : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).IsReduced (typeBWord m ω))
    (hlong : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m ω) =
        PaperLib.LSPath.longestWeyl (typeBSimplyConnectedRootDatum m)
          (typeBSimplyConnectedBase m))
    (η : Fin m → ℤ) :
    bcSimilarityWordEquiv m ω ''
        stringPolytope (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
          (typeBWord m ω) η =
      stringPolytope (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
        (typeCWord m ω) (bcSimilarityWeight m η) := by
  rw [stringPolytope_def, stringPolytope_def,
    Set.image_inter (bcSimilarityWordEquiv m ω).injective,
    cfl25_stringCone_similarity_typeBC m ω hred hlong,
    bcSimilarityWordEquiv_image_highestWeightRegion m ω η]

private theorem mem_stringPolytope_cast {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base}
    {l₁ l₂ : List b.support} (hl : l₁ = l₂) {η : X} {x : Fin l₁.length → ℝ} :
    (fun k : Fin l₂.length ↦ x (k.cast (congrArg List.length hl).symm)) ∈
        stringPolytope P b l₂ η ↔
      x ∈ stringPolytope P b l₁ η := by
  subst hl
  rfl

/-- Transport of Demazure string polytopes under `DemazureString.bcSimilarityWordEquiv` along any
reduced longest-element extension `ω ++ tail`. -/
theorem bcSimilarityWordEquiv_image_demazureStringPolytope (m : ℕ)
    (ω tail : List (Fin m))
    (hred : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).IsReduced (typeBWord m ω ++ typeBWord m tail))
    (hlong : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m ω ++ typeBWord m tail) =
        PaperLib.LSPath.longestWeyl (typeBSimplyConnectedRootDatum m)
          (typeBSimplyConnectedBase m))
    (η : Fin m → ℤ) :
    bcSimilarityWordEquiv m ω ''
        demazureStringPolytope (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
          (typeBWord m ω) (typeBWord m tail) η =
      demazureStringPolytope (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
        (typeCWord m ω) (typeCWord m tail) (bcSimilarityWeight m η) := by
  have hred' : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).IsReduced (typeBWord m (ω ++ tail)) := by
    rwa [typeBWord_append]
  have hlong' : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m (ω ++ tail)) =
        PaperLib.LSPath.longestWeyl (typeBSimplyConnectedRootDatum m)
          (typeBSimplyConnectedBase m) := by
    rwa [typeBWord_append]
  have hpoly := bcSimilarityWordEquiv_image_stringPolytope m (ω ++ tail) hred' hlong' η
  have hiff (x : Fin (typeBWord m ω).length → ℝ) :
      bcSimilarityWordEquiv m ω x ∈
          demazureStringPolytope (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
            (typeCWord m ω) (typeCWord m tail) (bcSimilarityWeight m η) ↔
        x ∈ demazureStringPolytope (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
          (typeBWord m ω) (typeBWord m tail) η := by
    rw [mem_demazureStringPolytope_iff, mem_demazureStringPolytope_iff]
    let xB : Fin (typeBWord m (ω ++ tail)).length → ℝ :=
      fun k ↦ if hk : (k : ℕ) < (typeBWord m ω).length then x ⟨k, hk⟩ else 0
    have hxB_cast :
        (fun k : Fin (typeBWord m ω ++ typeBWord m tail).length ↦
          if hk : (k : ℕ) < (typeBWord m ω).length then x ⟨k, hk⟩ else 0) =
        fun k : Fin (typeBWord m ω ++ typeBWord m tail).length ↦
          xB (k.cast (congrArg List.length (typeBWord_append m ω tail).symm)) := by
      ext k
      simp only [xB, Fin.val_cast]
    have hxC_cast :
        (fun k : Fin (typeCWord m ω ++ typeCWord m tail).length ↦
          if hk : (k : ℕ) < (typeCWord m ω).length then
            bcSimilarityWordEquiv m ω x ⟨k, hk⟩
          else 0) =
        fun k : Fin (typeCWord m ω ++ typeCWord m tail).length ↦
          (bcSimilarityWordEquiv m (ω ++ tail) xB)
            (k.cast (congrArg List.length (typeCWord_append m ω tail).symm)) := by
      ext k
      rw [bcSimilarityWordEquiv_padZero]
      simp only [Fin.val_cast]
    rw [hxB_cast, hxC_cast, mem_stringPolytope_cast (typeBWord_append m ω tail),
      mem_stringPolytope_cast (typeCWord_append m ω tail)]
    constructor
    · intro hxC
      have hmem : bcSimilarityWordEquiv m (ω ++ tail) xB ∈
          bcSimilarityWordEquiv m (ω ++ tail) ''
            stringPolytope (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
              (typeBWord m (ω ++ tail)) η := by
        rw [hpoly]
        exact hxC
      rcases hmem with ⟨z, hz, hzx⟩
      rwa [← (bcSimilarityWordEquiv m (ω ++ tail)).injective hzx]
    · intro hxB
      rw [← hpoly]
      exact ⟨xB, hxB, rfl⟩
  ext y
  rw [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).mpr hx
  · intro hy
    refine ⟨(bcSimilarityWordEquiv m ω).symm y, ?_, (bcSimilarityWordEquiv m ω).apply_symm_apply y⟩
    exact (hiff _).mp (by simpa only [LinearEquiv.apply_symm_apply] using hy)

/-- Direct `Fin ω.length → ℝ` transport of Demazure string polytopes under
`DemazureString.bcSimilarityMap`. -/
theorem bcSimilarityMap_image_demazureStringPolytope (m : ℕ)
    (ω tail : List (Fin m))
    (hred : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).IsReduced (typeBWord m ω ++ typeBWord m tail))
    (hlong : (TauCeti.weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m ω ++ typeBWord m tail) =
        PaperLib.LSPath.longestWeyl (typeBSimplyConnectedRootDatum m)
          (typeBSimplyConnectedBase m))
    (η : Fin m → ℤ) :
    bcSimilarityMap m ω ''
        ((typeBWordCast m ω).symm ''
          demazureStringPolytope (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)
            (typeBWord m ω) (typeBWord m tail) η) =
      (typeCWordCast m ω).symm ''
        demazureStringPolytope (typeCSimplyConnectedRootDatum m) (typeCSimplyConnectedBase m)
          (typeCWord m ω) (typeCWord m tail) (bcSimilarityWeight m η) := by
  rw [Set.image_image, ← bcSimilarityWordEquiv_image_demazureStringPolytope m ω tail hred hlong η,
    Set.image_image]
  congr 1

end SimilarityTheorem

/-! ### Rank-one direct verification and rank-two sharpness counterexample -/

section BaseCaseAndSharpness

open TauCeti PaperLib.LSPath TauCeti.NormalCrystal TauCeti.PLPath
open TauCeti.LSPath (straight toPLPath_straight)

private theorem one_mem_stringCone_of_coroot'_eq_one {ι X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y) [Finite ι] [P.IsReduced]
    (b : P.Base) (s : b.support) {η : X} (hη : η ∈ P.dominantChamber b)
    (h1 : P.coroot' s η = 1) :
    (fun _ : Fin [s].length ↦ (1 : ℝ)) ∈ stringCone P b [s] := by
  have hφ : (crystal hη).φ s (straight η) = 1 := by
    have hε : (crystal hη).ε s (straight η) = 0 :=
      (crystal hη).ε_eq_zero_iff.mpr ((forall_crystal_e_eq_none_iff hη _).mpr rfl s)
    have hsub := (crystal hη).φ_sub_ε s (straight η)
    rw [crystal_wt_straight, hε, Nat.cast_zero, sub_zero, ← LinearMap.flip_apply] at hsub
    change ((crystal hη).φ s (straight η) : ℤ) = P.coroot' s η at hsub
    rw [h1] at hsub
    exact_mod_cast hsub
  obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.mp
    (((crystal hη).f_ne_none_iff (i := s) (x := straight η)).mpr (by omega))
  have hεπ : (crystal hη).ε s π = 1 := by
    have h := (crystal hη).ε_of_f_eq_some hπ
    have h0 : (crystal hη).ε s (straight η) = 0 :=
      (crystal hη).ε_eq_zero_iff.mpr ((forall_crystal_e_eq_none_iff hη _).mpr rfl s)
    omega
  have hhead : (crystal hη).stringHeadWord [s] π = straight η := by
    rw [stringHeadWord_cons, stringHeadWord_nil, (crystal hη).stringHead_of_f_eq_some s hπ,
      (crystal hη).stringHead_eq_of_e_eq_none s ((forall_crystal_e_eq_none_iff hη _).mpr rfl s)]
  have hmem := stringCoord_mem_stringCone P b hη π hhead
  have hvec :
      (fun k : Fin [s].length ↦ ((crystal hη).stringCoord [s] π k : ℝ)) =
      fun _ ↦ (1 : ℝ) := by
    ext k
    fin_cases k
    simp [stringCoord_cons_zero, hεπ]
  rwa [hvec] at hmem

/-- **Rank-one base case** (standard Lean axioms): at `m = 1` and `ω = [0]`, both `B₁` and `C₁`
string cones equal the nonnegative ray `{ x | 0 ≤ x 0 }`, and `bcSimilarityWordEquiv 1 [0]` sends
the `B₁` string cone onto the `C₁` string cone directly from the rank-one crystal definition. -/
theorem cfl25_stringCone_similarity_rankOne :
    bcSimilarityWordEquiv 1 [0] ''
        stringCone (typeBSimplyConnectedRootDatum 1) (typeBSimplyConnectedBase 1)
          (typeBWord 1 [0]) =
      stringCone (typeCSimplyConnectedRootDatum 1) (typeCSimplyConnectedBase 1)
        (typeCWord 1 [0]) := by
  let sB : (typeBSimplyConnectedBase 1).support := typeBSimpleSupport 1 0
  let sC : (typeCSimplyConnectedBase 1).support := typeCSimpleSupport 1 0
  have hBword : typeBWord 1 [0] = [sB] := rfl
  have hCword : typeCWord 1 [0] = [sC] := rfl
  have hηB : (Pi.single 0 1 : Fin 1 → ℤ) ∈
      (typeBSimplyConnectedRootDatum 1).dominantChamber (typeBSimplyConnectedBase 1) := by
    rw [mem_dominantChamber]
    intro r hr
    have hr0 : r = typeBSimpleIndex 1 0 := Fin.ext (by
      have := mem_typeBSimplyConnectedBase_support.mp hr
      rw [typeBSimpleIndex_val]
      omega)
    rw [hr0, LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
      coroot_typeBSimpleIndex, dotProduct_single, mul_one]
    simp
  have hηC : (Pi.single 0 1 : Fin 1 → ℤ) ∈
      (typeCSimplyConnectedRootDatum 1).dominantChamber (typeCSimplyConnectedBase 1) := by
    rw [mem_dominantChamber]
    intro r hr
    have hr0 : r = typeCSimpleIndex 1 0 := Fin.ext (by
      have := mem_support_typeCSimplyConnectedBase.mp hr
      rw [typeCSimpleIndex_val]
      omega)
    rw [hr0, LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum,
      coroot_typeCSimpleIndex, dotProduct_single, mul_one]
    simp
  have h1B : (typeBSimplyConnectedRootDatum 1).coroot' sB (Pi.single 0 1 : Fin 1 → ℤ) = 1 := by
    rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum]
    change (Pi.single 0 1 : Fin 1 → ℤ) ⬝ᵥ
      (typeBSimplyConnectedRootDatum 1).coroot (typeBSimpleIndex 1 0) = 1
    rw [coroot_typeBSimpleIndex, dotProduct_single, mul_one, Pi.single_eq_same]
  have h1C : (typeCSimplyConnectedRootDatum 1).coroot' sC (Pi.single 0 1 : Fin 1 → ℤ) = 1 := by
    rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum]
    change (Pi.single 0 1 : Fin 1 → ℤ) ⬝ᵥ
      (typeCSimplyConnectedRootDatum 1).coroot (typeCSimpleIndex 1 0) = 1
    rw [coroot_typeCSimpleIndex, dotProduct_single, mul_one, Pi.single_eq_same]
  let iB : Fin (typeBWord 1 [0]).length := ⟨0, by rw [length_typeBWord]; decide⟩
  let iC : Fin (typeCWord 1 [0]).length := ⟨0, by rw [length_typeCWord]; decide⟩
  have hconeB :
      stringCone (typeBSimplyConnectedRootDatum 1) (typeBSimplyConnectedBase 1) (typeBWord 1 [0]) =
      { x | 0 ≤ x iB } := by
    ext x
    refine ⟨fun hx ↦ nonneg_of_mem_stringCone _ _ hx iB, fun hx0 ↦ ?_⟩
    have hsmul : x = x iB • fun _ : Fin (typeBWord 1 [0]).length ↦ (1 : ℝ) := by
      ext k
      have hlenB : (typeBWord 1 [0]).length = 1 := length_typeBWord 1 [0]
      have hk : k = iB := Fin.ext (by have := k.isLt; omega)
      simp [hk]
    rw [hsmul]
    exact smul_mem_stringCone _ _ hx0 (one_mem_stringCone_of_coroot'_eq_one _ _ sB hηB h1B)
  have hconeC :
      stringCone (typeCSimplyConnectedRootDatum 1) (typeCSimplyConnectedBase 1) (typeCWord 1 [0]) =
      { y | 0 ≤ y iC } := by
    ext y
    refine ⟨fun hy ↦ nonneg_of_mem_stringCone _ _ hy iC, fun hy0 ↦ ?_⟩
    have hsmul : y = y iC • fun _ : Fin (typeCWord 1 [0]).length ↦ (1 : ℝ) := by
      ext k
      have hlenC : (typeCWord 1 [0]).length = 1 := length_typeCWord 1 [0]
      have hk : k = iC := Fin.ext (by have := k.isLt; omega)
      simp [hk]
    rw [hsmul]
    exact smul_mem_stringCone _ _ hy0 (one_mem_stringCone_of_coroot'_eq_one _ _ sC hηC h1C)
  rw [hconeB, hconeC]
  ext y
  rw [Set.mem_image]
  have hfac : bcSimilarityFactor 1 (0 : Fin 1) = 1 := bcSimilarityFactor_last (m := 1) rfl
  have hcastB :
      iC.cast ((length_typeCWord 1 [0]).trans (length_typeBWord 1 [0]).symm) = iB := rfl
  have hcastC :
      iB.cast ((length_typeBWord 1 [0]).trans (length_typeCWord 1 [0]).symm) = iC := rfl
  constructor
  · rintro ⟨x, hx, rfl⟩
    change 0 ≤ bcSimilarityWordEquiv 1 [0] x iC
    have h0 : ([0] : List (Fin 1))[iC.val]'(by rw [← length_typeCWord 1 [0]]; exact iC.isLt) =
        0 := rfl
    rw [bcSimilarityWordEquiv_apply, h0, hfac, Nat.cast_one, one_mul, hcastB]
    exact hx
  · intro hy
    refine ⟨(bcSimilarityWordEquiv 1 [0]).symm y, ?_,
      (bcSimilarityWordEquiv 1 [0]).apply_symm_apply y⟩
    change 0 ≤ (bcSimilarityWordEquiv 1 [0]).symm y iB
    have h0 : ([0] : List (Fin 1))[iB.val]'(by rw [← length_typeBWord 1 [0]]; exact iB.isLt) =
        0 := rfl
    rw [bcSimilarityWordEquiv_symm_apply, h0, hfac, Nat.cast_one, div_one, hcastC]
    exact hy

private theorem minHeight_le_of_lower_eq_some {𝕜 V : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {f g : Module.Dual 𝕜 V} {x : V} (hgx : g x ≤ 0) {p q : PLPath 𝕜 V}
    (hpq : lower f x p = some q) :
    q.minHeight g ≤ p.minHeight g - g x := by
  have hpq' := hpq
  rw [← ofSegments_segments p, lower_ofSegments] at hpq'
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hpq'
  rw [listLower_def] at hr
  split_ifs at hr with hcond
  obtain rfl := Option.some.inj hr
  obtain ⟨n, hn⟩ := exists_listMinHeight_eq (f := g) p.segments
  let l₁ : List V := p.segments.take n
  let l₂ : List V := p.segments.drop n
  let c : 𝕜 := listMinHeight f p.segments + 1
  let c' : 𝕜 := min c (f l₁.sum + listMinHeight f l₂)
  let s : 𝕜 := min (f l₁.sum) c' - min (listMinHeight f l₁) c'
  have hsplit : p.segments = l₁ ++ l₂ := (List.take_append_drop n p.segments).symm
  have hmin_p : listMinHeight f p.segments =
      min (listMinHeight f l₁) (f l₁.sum + listMinHeight f l₂) := by
    conv_lhs => rw [hsplit, listMinHeight_append]
  have hs_nonneg : 0 ≤ s :=
    sub_nonneg.mpr (min_le_min_right c' (listMinHeight_le_apply_sum (f := f) l₁))
  have hs_le_one : s ≤ 1 := by
    have hc'_le : min (f l₁.sum) c' ≤ c := (min_le_right _ _).trans (min_le_left _ _)
    have hmin_le : listMinHeight f p.segments ≤ min (listMinHeight f l₁) c' := by
      refine le_min (hmin_p ▸ min_le_left _ _) (le_min (by simp [c]) ?_)
      exact hmin_p ▸ min_le_right _ _
    dsimp only [s, c] at hc'_le hmin_le ⊢
    linarith
  have hq_le : (ofSegments 𝕜 (reflectRecords f x c p.segments)).minHeight g ≤
      g (reflectRecords f x c' l₁).sum := by
    rw [minHeight_ofSegments]
    conv_lhs => rw [hsplit, reflectRecords_append]
    have happ := listMinHeight_append (f := g)
      (reflectRecords f x (min c (f l₁.sum + listMinHeight f l₂)) l₁)
      (reflectRecords f x (c - f l₁.sum) l₂)
    exact (happ ▸ min_le_left _ _).trans (listMinHeight_le_apply_sum (f := g) _)
  have hsum_g : g (reflectRecords f x c' l₁).sum = p.minHeight g - s * g x := by
    rw [sum_reflectRecords, map_sub, map_smul, smul_eq_mul, minHeight_def, hn]
  have hmul : -s * g x ≤ -g x := by
    have hneg : 0 ≤ -g x := neg_nonneg.mpr hgx
    calc
      -s * g x = s * (-g x) := by ring
      _ ≤ 1 * (-g x) := mul_le_mul_of_nonneg_right hs_le_one hneg
      _ = -g x := one_mul _
  rw [hsum_g] at hq_le
  linarith

private theorem minHeight_le_of_fIter_eq_some {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {η : X}
    (hη : η ∈ P.dominantChamber b) (i j : b.support)
    (hij : P.coroot' j (P.root i) ≤ 0) (n : ℕ) {p q : LSPath P b η}
    (hpq : (crystal hη).fIter i n p = some q) :
    (q.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P j) ≤
      (p.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P j) -
        (n : ℚ) * (P.coroot' j (P.root i) : ℚ) := by
  induction n generalizing p with
  | zero =>
    rw [fIter_zero, Option.some.injEq] at hpq
    subst hpq
    simp
  | succ n ih =>
    rw [fIter_succ, Option.bind_eq_some_iff] at hpq
    obtain ⟨z, hpz, hzq⟩ := hpq
    have hg : ratCorootForm P j (ratWeightMap P (P.root i)) ≤ 0 := by
      rw [ratCorootForm_apply_ratWeightMap]
      exact_mod_cast hij
    have hstep := minHeight_le_of_lower_eq_some hg ((crystal_f_eq_some_iff hη).mp hpz)
    rw [ratCorootForm_apply_ratWeightMap] at hstep
    have hrest := ih hzq
    push_cast
    linarith

private theorem typeB2_ineq_of_mem_stringCone
    {x : Fin (typeBWord 2 [0, 1, 0, 1]).length → ℝ}
    (hx : x ∈ stringCone (typeBSimplyConnectedRootDatum 2) (typeBSimplyConnectedBase 2)
      (typeBWord 2 [0, 1, 0, 1])) :
    x ⟨2, by decide⟩ ≤ x ⟨1, by decide⟩ := by
  let B₂ := typeBSimplyConnectedRootDatum 2
  let bB₂ := typeBSimplyConnectedBase 2
  let ω := typeBWord 2 [0, 1, 0, 1]
  let C_ineq : ConvexCone ℝ (Fin ω.length → ℝ) :=
    { carrier := { v | v ⟨2, by decide⟩ ≤ v ⟨1, by decide⟩ }
      smul_mem' := fun _ hc _ hv ↦ mul_le_mul_of_nonneg_left hv hc.le
      add_mem' := fun _ hv₁ _ hv₂ ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply]
        exact add_le_add hv₁ hv₂ }
  have hsub : (ConvexCone.hull ℝ (stringCoordinateSet B₂ bB₂ ω) : Set (Fin ω.length → ℝ)) ⊆
      C_ineq := by
    refine ConvexCone.hull_min ?_
    intro v hv0
    rw [mem_stringCoordinateSet_iff] at hv0
    rcases hv0 with ⟨η, hη, π, -, hv⟩
    change v ⟨2, by decide⟩ ≤ v ⟨1, by decide⟩
    rw [hv ⟨2, by decide⟩, hv ⟨1, by decide⟩]
    let s₀ : bB₂.support := typeBSimpleSupport 2 0
    let s₁ : bB₂.support := typeBSimpleSupport 2 1
    let b₁ := (crystal hη).stringHead s₀ π
    let b₂ := (crystal hη).stringHead s₁ b₁
    have hcor : B₂.coroot' s₀ (B₂.root s₁) = -1 := by
      change B₂.coroot' (typeBSimpleIndex 2 0) (B₂.root (typeBSimpleIndex 2 1)) = -1
      rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
        root_typeBSimpleIndex, coroot_typeBSimpleIndex, dotProduct_single, mul_one,
        CartanMatrix.B_two]
      decide
    have hmin := minHeight_le_of_fIter_eq_some hη s₁ s₀ (by rw [hcor]; decide)
      ((crystal hη).ε s₁ b₁) ((crystal hη).fIter_ε_stringHead s₁ b₁)
    have hb1 : (b₁.toPLPath ℚ (ratWeightMap B₂)).minHeight (ratCorootForm B₂ s₀) = 0 := by
      have hε := crystal_ε_cast hη s₀ b₁
      rw [(crystal hη).ε_stringHead s₀ π, Nat.cast_zero] at hε
      linarith
    have hb2 : (b₂.toPLPath ℚ (ratWeightMap B₂)).minHeight (ratCorootForm B₂ s₀) =
        -((crystal hη).ε s₀ b₂ : ℚ) := by
      have hε := crystal_ε_cast hη s₀ b₂
      linarith
    rw [hb1, hb2, hcor] at hmin
    have hq : ((crystal hη).ε s₀ b₂ : ℚ) ≤ ((crystal hη).ε s₁ b₁ : ℚ) := by
      push_cast at hmin
      linarith
    have hnat : (crystal hη).ε s₀ b₂ ≤ (crystal hη).ε s₁ b₁ := by exact_mod_cast hq
    have hv1 : (crystal hη).stringCoord ω π ⟨1, by decide⟩ = (crystal hη).ε s₁ b₁ := by
      change (crystal hη).stringCoord (s₀ :: [s₁, s₀, s₁]) π (Fin.succ ⟨0, by decide⟩) = _
      rw [stringCoord_cons_succ,
        show (⟨0, by decide⟩ : Fin [s₁, s₀, s₁].length) = 0 from rfl, stringCoord_cons_zero]
    have hv2 : (crystal hη).stringCoord ω π ⟨2, by decide⟩ = (crystal hη).ε s₀ b₂ := by
      change (crystal hη).stringCoord (s₀ :: s₁ :: [s₀, s₁]) π
        (Fin.succ (Fin.succ ⟨0, by decide⟩)) = _
      rw [stringCoord_cons_succ, stringCoord_cons_succ,
        show (⟨0, by decide⟩ : Fin [s₀, s₁].length) = 0 from rfl, stringCoord_cons_zero]
    rw [hv1, hv2]
    exact Nat.cast_le.mpr hnat
  have hclosed : IsClosed (C_ineq : Set (Fin ω.length → ℝ)) :=
    isClosed_le (continuous_apply (⟨2, by decide⟩ : Fin ω.length))
      (continuous_apply (⟨1, by decide⟩ : Fin ω.length))
  rw [stringCone_def] at hx
  exact (hclosed.closure_subset_iff.mpr hsub) hx

private theorem typeC2_witness_mem_stringCone :
    (fun k : Fin (typeCWord 2 [0, 1, 0, 1]).length ↦
        if k.val = 1 then (1 : ℝ) else if k.val = 2 then 2 else 0) ∈
      stringCone (typeCSimplyConnectedRootDatum 2) (typeCSimplyConnectedBase 2)
        (typeCWord 2 [0, 1, 0, 1]) := by
  let C₂ := typeCSimplyConnectedRootDatum 2
  let bC₂ := typeCSimplyConnectedBase 2
  let s₀ : bC₂.support := typeCSimpleSupport 2 0
  let s₁ : bC₂.support := typeCSimpleSupport 2 1
  let η : Fin 2 → ℤ := Pi.single 0 2
  have hη : η ∈ C₂.dominantChamber bC₂ := by
    rw [mem_dominantChamber]
    intro r hr
    have hrlt : (r : ℕ) < 2 := mem_support_typeCSimplyConnectedBase.mp hr
    let i : Fin 2 := ⟨r, hrlt⟩
    have hri : r = typeCSimpleIndex 2 i := Fin.ext (by simp [i, typeCSimpleIndex_val])
    rw [hri, LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum,
      coroot_typeCSimpleIndex, dotProduct_single, mul_one]
    dsimp only [η]
    rw [Pi.single_apply]
    split_ifs <;> decide
  have hcor0_η : C₂.coroot' s₀ η = 2 := by
    change C₂.coroot' (typeCSimpleIndex 2 0) η = 2
    rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum]
    rw [coroot_typeCSimpleIndex, dotProduct_single, mul_one]
    decide
  have hcor0_apply (v : Fin 2 → ℤ) : C₂.coroot' s₀ v = v 0 := by
    rw [LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum]
    change v ⬝ᵥ C₂.coroot (typeCSimpleIndex 2 0) = v 0
    rw [coroot_typeCSimpleIndex, dotProduct_single, mul_one]
  have hroot0 : C₂.root s₀ = fun k ↦ CartanMatrix.C 2 0 k :=
    root_typeCSimpleIndex 0
  have hroot1 : C₂.root s₁ = fun k ↦ CartanMatrix.C 2 1 k :=
    root_typeCSimpleIndex 1
  let F₀ := ratCorootForm C₂ s₀
  let F₁ := ratCorootForm C₂ s₁
  let α₀ := ratWeightMap C₂ (C₂.root s₀)
  let α₁ := ratWeightMap C₂ (C₂.root s₁)
  let u₀ : LSPath C₂ bC₂ η := straight η
  have hφ_u₀ : (crystal hη).φ s₀ u₀ = 2 := by
    have hε : (crystal hη).ε s₀ u₀ = 0 :=
      (crystal hη).ε_eq_zero_iff.mpr ((forall_crystal_e_eq_none_iff hη _).mpr rfl s₀)
    have hsub := (crystal hη).φ_sub_ε s₀ u₀
    rw [crystal_wt_straight, hε, Nat.cast_zero, sub_zero, ← LinearMap.flip_apply] at hsub
    change ((crystal hη).φ s₀ u₀ : ℤ) = C₂.coroot' s₀ η at hsub
    rw [hcor0_η] at hsub
    exact_mod_cast hsub
  obtain ⟨u_mid, hu_mid⟩ := Option.ne_none_iff_exists'.mp
    (((crystal hη).f_ne_none_iff (i := s₀) (x := u₀)).mpr (by omega))
  let w₁ : Fin 2 → ℤ := Pi.single 0 1 - C₂.root s₀
  have hw₁_two : (2 : ℕ) • w₁ = C₂.root s₁ := by
    ext k
    dsimp only [w₁]
    rw [Pi.smul_apply, Pi.sub_apply, hroot0, hroot1]
    fin_cases k
    · change (2 : ℕ) • ((Pi.single 0 1 : Fin 2 → ℤ) 0 - CartanMatrix.C 2 0 0) =
        CartanMatrix.C 2 1 0
      rw [Pi.single_eq_same, CartanMatrix.C_two]
      decide
    · change (2 : ℕ) • ((Pi.single 0 1 : Fin 2 → ℤ) 1 - CartanMatrix.C 2 0 1) =
        CartanMatrix.C 2 1 1
      rw [Pi.single_eq_of_ne (by decide), CartanMatrix.C_two]
      decide
  have hu_mid_pl : u_mid.toPLPath ℚ (ratWeightMap C₂) =
      ofSegments ℚ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] := by
    have hlow := (crystal_f_eq_some_iff hη).mp hu_mid
    change PLPath.lower F₀ α₀ (u₀.toPLPath ℚ (ratWeightMap C₂)) =
      some (u_mid.toPLPath ℚ (ratWeightMap C₂)) at hlow
    rw [toPLPath_straight] at hlow
    have hF₀η : 1 ≤ F₀ (ratWeightMap C₂ η) := by
      rw [ratCorootForm_apply_ratWeightMap, hcor0_η]
      norm_num
    have hlow_eq := lower_straight (f := F₀) (x := α₀) hF₀η
    have hη2 : ratWeightMap C₂ η = (2 : ℚ) • ratWeightMap C₂ (Pi.single 0 1) := by
      have hsingle : η = (2 : ℕ) • (Pi.single 0 1 : Fin 2 → ℤ) := by
        ext k; fin_cases k <;> decide
      rw [hsingle, map_nsmul]
      exact (Nat.cast_smul_eq_nsmul ℚ 2 _).symm
    have hF₀2 : F₀ (ratWeightMap C₂ η) = 2 := by
      rw [ratCorootForm_apply_ratWeightMap, hcor0_η]; norm_num
    have hpre : Module.preReflection α₀ F₀ ((F₀ (ratWeightMap C₂ η))⁻¹ • ratWeightMap C₂ η) =
        ratWeightMap C₂ w₁ := by
      rw [hF₀2, hη2, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
        Module.preReflection_apply, ratCorootForm_apply_ratWeightMap, hcor0_apply,
        Pi.single_eq_same, Int.cast_one, one_smul]
      dsimp only [w₁, α₀]
      rw [map_sub]
    have hrem : (1 - (F₀ (ratWeightMap C₂ η))⁻¹) • ratWeightMap C₂ η =
        ratWeightMap C₂ (Pi.single 0 1) := by
      rw [hF₀2, hη2, smul_smul]
      norm_num
    have hseg :
        PLPath.straight ℚ (ratWeightMap C₂ w₁) *
          PLPath.straight ℚ (ratWeightMap C₂ (Pi.single 0 1)) =
        ofSegments ℚ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] := by
      rw [straight_def, straight_def, ← ofSegments_append]
      rfl
    rw [hpre, hrem, hseg] at hlow_eq
    exact Option.some.inj (hlow.symm.trans hlow_eq)
  have hF₀w₁ : F₀ (ratWeightMap C₂ w₁) = -1 := by
    rw [ratCorootForm_apply_ratWeightMap, hcor0_apply]
    have hw₁0 : w₁ 0 = -1 := by
      dsimp only [w₁]
      rw [Pi.sub_apply, Pi.single_eq_same, hroot0]
      dsimp only
      rw [CartanMatrix.C_two]
      decide
    rw [hw₁0]
    norm_num
  have hF₀e₁ : F₀ (ratWeightMap C₂ (Pi.single 0 1)) = 1 := by
    rw [ratCorootForm_apply_ratWeightMap, hcor0_apply, Pi.single_eq_same]; norm_num
  have hφ_umid : (crystal hη).φ s₀ u_mid = 1 := by
    have h := (crystal hη).φ_of_f_eq_some hu_mid
    omega
  obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.mp
    (((crystal hη).f_ne_none_iff (i := s₀) (x := u_mid)).mpr (by omega))
  have hu₁_pl : u₁.toPLPath ℚ (ratWeightMap C₂) = straight ℚ α₁ := by
    have hlow := (crystal_f_eq_some_iff hη).mp hu₁
    change PLPath.lower F₀ α₀ (u_mid.toPLPath ℚ (ratWeightMap C₂)) =
      some (u₁.toPLPath ℚ (ratWeightMap C₂)) at hlow
    rw [hu_mid_pl, lower_ofSegments] at hlow
    have hmin_l : listMinHeight F₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] = -1 := by
      simp [listMinHeight_cons, hF₀w₁, hF₀e₁]
    have hsum_l : F₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)].sum = 0 := by
      simp [hF₀w₁, hF₀e₁]
    have h1_le : 1 ≤ F₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)].sum -
        listMinHeight F₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] := by
      rw [hsum_l, hmin_l]; norm_num
    have hrr1 : min (F₀ (ratWeightMap C₂ w₁) + listMinHeight F₀ [ratWeightMap C₂ (Pi.single 0 1)])
        (listMinHeight F₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] + 1) ≤ 0 := by
      rw [hF₀w₁, hmin_l]; simp [hF₀e₁]
    have hrr2 : 0 < min (F₀ (ratWeightMap C₂ (Pi.single 0 1)) + listMinHeight F₀ [])
        (listMinHeight F₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] + 1 -
          F₀ (ratWeightMap C₂ w₁)) := by
      rw [hF₀e₁, hmin_l, hF₀w₁, listMinHeight_nil]; norm_num
    have hpre1 : Module.preReflection α₀ F₀
        ((min (F₀ (ratWeightMap C₂ (Pi.single 0 1)) + listMinHeight F₀ [])
          (listMinHeight F₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] + 1 -
            F₀ (ratWeightMap C₂ w₁)) / F₀ (ratWeightMap C₂ (Pi.single 0 1))) •
          ratWeightMap C₂ (Pi.single 0 1)) = ratWeightMap C₂ w₁ := by
      rw [hF₀e₁, hmin_l, hF₀w₁, listMinHeight_nil]
      have hcoeff : min ((1 : ℚ) + 0) ((-1 : ℚ) + 1 - (-1)) / 1 = 1 := by norm_num
      rw [hcoeff, one_smul, Module.preReflection_apply, ratCorootForm_apply_ratWeightMap,
        hcor0_apply, Pi.single_eq_same]
      norm_num
      dsimp only [w₁, α₀]
      rw [map_sub]
    have hrem1 :
        (1 - min (F₀ (ratWeightMap C₂ (Pi.single 0 1)) + listMinHeight F₀ [])
          (listMinHeight F₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] + 1 -
            F₀ (ratWeightMap C₂ w₁)) / F₀ (ratWeightMap C₂ (Pi.single 0 1))) •
          ratWeightMap C₂ (Pi.single 0 1) = 0 := by
      rw [hF₀e₁, hmin_l, hF₀w₁, listMinHeight_nil]
      norm_num
    have hll : listLower F₀ α₀ [ratWeightMap C₂ w₁, ratWeightMap C₂ (Pi.single 0 1)] =
        some [ratWeightMap C₂ w₁, ratWeightMap C₂ w₁, 0] := by
      rw [listLower_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h1_le hnot,
        reflectRecords_cons_of_nonpos hrr1, reflectRecords_cons_of_pos hrr2, reflectRecords_nil,
        hpre1, hrem1]
    rw [hll, Option.map_some, Option.some.injEq] at hlow
    have hmerge : ofSegments ℚ [ratWeightMap C₂ w₁, ratWeightMap C₂ w₁, 0] = straight ℚ α₁ := by
      rw [ofSegments_cons, ofSegments_cons, ofSegments_zero_cons, ofSegments_nil, mul_one,
        ← straight_add SameRay.rfl, ← two_smul ℚ (ratWeightMap C₂ w₁)]
      congr 1
      dsimp only [α₁]
      rw [← hw₁_two, map_nsmul]
      exact (Nat.cast_smul_eq_nsmul ℚ 2 _).symm
    exact hlow.symm.trans hmerge
  have hF₁α₁ : F₁ α₁ = 2 := ratCorootForm_apply_root C₂ s₁
  have hε_u₁ : (crystal hη).ε s₁ u₁ = 0 := by
    have hε := crystal_ε_cast hη s₁ u₁
    rw [hu₁_pl, minHeight_straight] at hε
    change ((crystal hη).ε s₁ u₁ : ℚ) = -min 0 (F₁ α₁) at hε
    rw [hF₁α₁] at hε
    have hzero : (-min (0 : ℚ) 2) = ((0 : ℕ) : ℚ) := by norm_num
    exact Nat.cast_injective (hε.trans hzero)
  have hφ_u₁ : (crystal hη).φ s₁ u₁ = 2 := by
    have hφ := crystal_φ_cast hη s₁ u₁
    rw [hu₁_pl, minHeight_straight, endpoint_straight] at hφ
    change ((crystal hη).φ s₁ u₁ : ℚ) = F₁ α₁ - min 0 (F₁ α₁) at hφ
    rw [hF₁α₁] at hφ
    have htwo : (2 : ℚ) - min (0 : ℚ) 2 = ((2 : ℕ) : ℚ) := by norm_num
    exact Nat.cast_injective (hφ.trans htwo)
  obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.mp
    (((crystal hη).f_ne_none_iff (i := s₁) (x := u₁)).mpr (by omega))
  have hπ_pl : π.toPLPath ℚ (ratWeightMap C₂) =
      ofSegments ℚ [(-(1 / 2 : ℚ)) • α₁, (1 / 2 : ℚ) • α₁] := by
    have hlow := (crystal_f_eq_some_iff hη).mp hπ
    rw [hu₁_pl] at hlow
    change PLPath.lower F₁ α₁ (straight ℚ α₁) = some (π.toPLPath ℚ (ratWeightMap C₂)) at hlow
    have hlow_eq := lower_straight (f := F₁) (x := α₁) (by rw [hF₁α₁]; norm_num : 1 ≤ F₁ α₁)
    rw [hF₁α₁, Module.preReflection_apply, map_smul, smul_eq_mul, hF₁α₁] at hlow_eq
    have h1 : (2 : ℚ)⁻¹ • α₁ - ((2 : ℚ)⁻¹ * 2) • α₁ = (-(1 / 2 : ℚ)) • α₁ := by
      rw [inv_mul_cancel₀ (by norm_num), ← sub_smul]
      norm_num
    have h2 : (1 - (2 : ℚ)⁻¹) • α₁ = (1 / 2 : ℚ) • α₁ := by norm_num
    have hseg : PLPath.straight ℚ ((-(1 / 2 : ℚ)) • α₁) * PLPath.straight ℚ ((1 / 2 : ℚ) • α₁) =
        ofSegments ℚ [(-(1 / 2 : ℚ)) • α₁, (1 / 2 : ℚ) • α₁] := by
      rw [straight_def, straight_def, ← ofSegments_append]
      rfl
    rw [h1, h2, hseg] at hlow_eq
    exact Option.some.inj (hlow.symm.trans hlow_eq)
  have hF₀α₁ : F₀ α₁ = -2 := by
    rw [ratCorootForm_apply_ratWeightMap, hcor0_apply, hroot1, CartanMatrix.C_two]
    decide
  have hε0_π : (crystal hη).ε s₀ π = 0 := by
    have hε := crystal_ε_cast hη s₀ π
    rw [hπ_pl, minHeight_ofSegments, listMinHeight_cons, listMinHeight_cons, listMinHeight_nil,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hε
    change ((crystal hη).ε s₀ π : ℚ) =
      -min 0 (-(1 / 2 : ℚ) * F₀ α₁ + min 0 ((1 / 2 : ℚ) * F₀ α₁ + 0)) at hε
    rw [hF₀α₁] at hε
    have hzero :
        (-min (0 : ℚ) (-(1 / 2 : ℚ) * (-2) + min 0 ((1 / 2 : ℚ) * (-2) + 0))) =
          ((0 : ℕ) : ℚ) := by norm_num
    exact Nat.cast_injective (hε.trans hzero)
  have hhead0_π : (crystal hη).stringHead s₀ π = π :=
    (crystal hη).stringHead_eq_of_e_eq_none s₀ ((crystal hη).ε_eq_zero_iff.mp hε0_π)
  have hε1_π : (crystal hη).ε s₁ π = 1 := by
    have h := (crystal hη).ε_of_f_eq_some hπ
    omega
  have hhead1_π : (crystal hη).stringHead s₁ π = u₁ := by
    rw [(crystal hη).stringHead_of_f_eq_some s₁ hπ,
      (crystal hη).stringHead_eq_of_e_eq_none s₁ ((crystal hη).ε_eq_zero_iff.mp hε_u₁)]
  have hε0_u₁ : (crystal hη).ε s₀ u₁ = 2 := by
    have h0 : (crystal hη).ε s₀ u₀ = 0 :=
      (crystal hη).ε_eq_zero_iff.mpr ((forall_crystal_e_eq_none_iff hη _).mpr rfl s₀)
    have h1 := (crystal hη).ε_of_f_eq_some hu_mid
    have h2 := (crystal hη).ε_of_f_eq_some hu₁
    omega
  have hhead0_u₁ : (crystal hη).stringHead s₀ u₁ = u₀ := by
    rw [(crystal hη).stringHead_of_f_eq_some s₀ hu₁,
      (crystal hη).stringHead_of_f_eq_some s₀ hu_mid,
      (crystal hη).stringHead_eq_of_e_eq_none s₀ ((forall_crystal_e_eq_none_iff hη _).mpr rfl s₀)]
  have hε1_u₀ : (crystal hη).ε s₁ u₀ = 0 :=
    (crystal hη).ε_eq_zero_iff.mpr ((forall_crystal_e_eq_none_iff hη _).mpr rfl s₁)
  have hhead1_u₀ : (crystal hη).stringHead s₁ u₀ = u₀ :=
    (crystal hη).stringHead_eq_of_e_eq_none s₁ ((forall_crystal_e_eq_none_iff hη _).mpr rfl s₁)
  have hhead_full : (crystal hη).stringHeadWord (typeCWord 2 [0, 1, 0, 1]) π = straight η := by
    change (crystal hη).stringHeadWord [s₀, s₁, s₀, s₁] π = u₀
    rw [stringHeadWord_cons, hhead0_π, stringHeadWord_cons, hhead1_π,
      stringHeadWord_cons, hhead0_u₁, stringHeadWord_cons, hhead1_u₀, stringHeadWord_nil]
  have hmem := stringCoord_mem_stringCone C₂ bC₂ hη π hhead_full
  have hvec :
      (fun k : Fin (typeCWord 2 [0, 1, 0, 1]).length ↦
        ((crystal hη).stringCoord (typeCWord 2 [0, 1, 0, 1]) π k : ℝ)) =
      fun k ↦ if k.val = 1 then (1 : ℝ) else if k.val = 2 then 2 else 0 := by
    ext k
    fin_cases k
    · change ((crystal hη).stringCoord (s₀ :: [s₁, s₀, s₁]) π 0 : ℝ) = _
      rw [stringCoord_cons_zero, hε0_π]
      norm_num
    · change ((crystal hη).stringCoord (s₀ :: s₁ :: [s₀, s₁]) π (Fin.succ 0) : ℝ) = _
      rw [stringCoord_cons_succ, hhead0_π, stringCoord_cons_zero, hε1_π]
      norm_num
    · change ((crystal hη).stringCoord (s₀ :: s₁ :: s₀ :: [s₁]) π
        (Fin.succ (Fin.succ 0)) : ℝ) = _
      rw [stringCoord_cons_succ, hhead0_π, stringCoord_cons_succ, hhead1_π,
        stringCoord_cons_zero, hε0_u₁]
      norm_num
    · change ((crystal hη).stringCoord (s₀ :: s₁ :: s₀ :: [s₁]) π
        (Fin.succ (Fin.succ (Fin.succ 0))) : ℝ) = _
      rw [stringCoord_cons_succ, hhead0_π, stringCoord_cons_succ, hhead1_π,
        stringCoord_cons_succ, hhead0_u₁, stringCoord_cons_zero, hε1_u₀]
      norm_num
  rwa [hvec] at hmem

/-- **Sharpness counterexample in rank `2`** (standard Lean axioms): at `m = 2` and
`ω = [0, 1, 0, 1]`, the unscaled coordinate identification `typeBToCWordEquiv 2 [0, 1, 0, 1]` does
not send the `B₂` string cone onto the `C₂` string cone. -/
theorem cfl25_stringCone_similarity_sharpness_rankTwo :
    typeBToCWordEquiv 2 [0, 1, 0, 1] ''
        stringCone (typeBSimplyConnectedRootDatum 2) (typeBSimplyConnectedBase 2)
          (typeBWord 2 [0, 1, 0, 1]) ≠
      stringCone (typeCSimplyConnectedRootDatum 2) (typeCSimplyConnectedBase 2)
        (typeCWord 2 [0, 1, 0, 1]) := by
  intro heq
  have hy := typeC2_witness_mem_stringCone
  rw [← heq] at hy
  rcases hy with ⟨x, hx, hxy⟩
  have hineq := typeB2_ineq_of_mem_stringCone hx
  have h1 : (typeBToCWordEquiv 2 [0, 1, 0, 1] x) ⟨1, by decide⟩ = x ⟨1, by decide⟩ := rfl
  have h2 : (typeBToCWordEquiv 2 [0, 1, 0, 1] x) ⟨2, by decide⟩ = x ⟨2, by decide⟩ := rfl
  have hv1 := congrFun hxy ⟨1, by decide⟩
  have hv2 := congrFun hxy ⟨2, by decide⟩
  simp only at hv1 hv2
  rw [h1] at hv1
  rw [h2] at hv2
  norm_num at hv1 hv2
  linarith

end BaseCaseAndSharpness

end DemazureString
