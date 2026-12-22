module

public import PaperLib.LinearAlgebra.TensorAlgebra.ExtendedTensor
public import PaperLib.LinearAlgebra.TensorAlgebra.ShuffleGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorPower.Pairing
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Analysis.Normed.Module.PiTensorProduct.Projective.Seminorm

/-!
# Word-Coordinate Duality, Projective Tensor Norms, and Topological Dual of $T((\mathbb{R}^d))$

This module develops basis-induced word coordinates, deconcatenation convolution, coordinate
comparison with `TruncatedTensor R ι N`, the finite-word dual submodule $T(M^*)$, separated
projective tensor norms on $(\mathbb{R}^d)^{\otimes n}$, locally convex metrizable topological
algebra structures on $T((\mathbb{R}^d))$ and $T^{(N)}(\mathbb{R}^d)$, and the continuous linear
dual characterization of $T((\mathbb{R}^d))$:

1. **Word basis tensors, word-coordinate functionals, and finite-word dual
   (`wordBasisTensor`, `wordCoordLinearMap`, `ofWordFun`, `algEquivTruncatedTensor`,
   `wordDualSubmodule`)**: for any `b : Module.Basis ι R M`, word basis tensors and `R`-linear word
   coordinates satisfying deconcatenation convolution
   `wordCoordLinearMap b w (a * c) = List.wordConv ...`; closure of `wordDualSubmodule b` under
   left-multiplication pullback; and for finite `ι`, series synthesis `ofWordFun`, point
   separation, and the algebra isomorphism
   `TruncatedTensorAlgebra R M N ≃ₐ[R] TruncatedTensor R ι N`.
2. **Separated projective tensor norms and locally convex metrizable topology**:
   `ExtendedTensorAlgebra.instNormedAddCommGroupTensorPowerEuclidean` upgrades
   `PiTensorProduct.projectiveSeminorm` on `⨂[ℝ]^n (EuclideanSpace ℝ (Fin d))` to a separated
   `NormedAddCommGroup` with submultiplicative graded tensor concatenation
   (`TensorPower.norm_gMul_le`); `ExtendedTensorAlgebra` and `TruncatedTensorAlgebra` carry
   diamond-free product topologies, uniformities, locally convex structures, topological ring
   instances, countable-product / supremum metrics, and the continuous linear coordinate
   equivalence `TruncatedTensorAlgebra.continuousLinearEquivWordIndex`.
3. **Continuous linear dual characterization and concrete benchmarks**:
   `continuous_iff_mem_wordDualSubmodule` proves that an $\mathbb{R}$-linear functional on
   $T((\mathbb{R}^d))$ is continuous for the product topology if and only if it belongs to
   `wordDualSubmodule (EuclideanSpace.stdBasis d)`; concrete benchmark theorems establish
   non-commutativity of $T((\mathbb{R}^2))$ and non-invertibility at vanishing counit.

## Main declarations

- `ExtendedTensorAlgebra.wordBasisTensor`, `ExtendedTensorAlgebra.wordCoordLinearMap`,
  `TruncatedTensorAlgebra.wordCoordLinearMap`, `ExtendedTensorAlgebra.wordDualSubmodule`,
  `ExtendedTensorAlgebra.comp_mulLeft_mem_wordDualSubmodule`, `ExtendedTensorAlgebra.ofWordFun`,
  `ExtendedTensorAlgebra.wordCoordLinearEquiv`, `ExtendedTensorAlgebra.ext_wordCoord_iff`,
  `ExtendedTensorAlgebra.eq_of_forall_mem_wordDualSubmodule`,
  `TruncatedTensorAlgebra.algEquivTruncatedTensor`.
- `EuclideanSpace.stdBasis`,
  `ExtendedTensorAlgebra.instNormedAddCommGroupTensorPowerEuclidean`,
  `TensorPower.norm_gMul_le`, `TensorPower.continuous_gMul`,
  `ExtendedTensorAlgebra.instTopologicalSpace`, `ExtendedTensorAlgebra.instUniformSpace`,
  `ExtendedTensorAlgebra.instLocallyConvexSpaceEuclidean`,
  `ExtendedTensorAlgebra.instIsTopologicalRingEuclidean`,
  `ExtendedTensorAlgebra.instMetricSpaceEuclidean`,
  `TruncatedTensorAlgebra.instTopologicalSpace`, `TruncatedTensorAlgebra.instUniformSpace`,
  `TruncatedTensorAlgebra.instLocallyConvexSpaceEuclidean`,
  `TruncatedTensorAlgebra.instIsTopologicalRingEuclidean`,
  `TruncatedTensorAlgebra.instMetricSpaceEuclidean`,
  `TruncatedTensorAlgebra.continuousLinearEquivWordIndex`.
- `ExtendedTensorAlgebra.continuous_truncateAlgHom`,
  `TruncatedTensorAlgebra.continuous_truncateLE`,
  `ExtendedTensorAlgebra.continuous_counitAlgHom`,
  `ExtendedTensorAlgebra.continuous_levelOneLinearMap`,
  `ExtendedTensorAlgebra.continuous_invOfCounitOne`,
  `TruncatedTensorAlgebra.continuous_invOfCounitOne`,
  `ExtendedTensorAlgebra.continuous_wordCoordLinearMap`,
  `ExtendedTensorAlgebra.continuous_ofWordFun`,
  `ExtendedTensorAlgebra.continuous_iff_mem_wordDualSubmodule`,
  `ExtendedTensorAlgebra.not_comm_euclidean_two`,
  `ExtendedTensorAlgebra.not_isUnit_of_counitAlgHom_eq_zero`,
  `TruncatedTensorAlgebra.not_isUnit_of_counitAlgHom_eq_zero`.

## References

* Walter Schachermayer, Josef Teichmann, Valentin Tissot-Daguette, *An Elementary Proof of the
  Hambly-Lyons Uniqueness Theorem*, arXiv:2609.12283 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct PiCountable
open Topology

/-! ### 1. Word Basis Tensors, Word-Coordinate Functionals, and Finite-Word Dual -/

namespace ExtendedTensorAlgebra

section WordCoordinates

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private noncomputable def gMulBilinear' (k m : ℕ) :
    ⨂[R]^k M →ₗ[R] ⨂[R]^m M →ₗ[R] ⨂[R]^(k + m) M :=
  (TensorProduct.mk R (⨂[R]^k M) (⨂[R]^m M)).compr₂
    (TensorPower.mulEquiv (R := R) (M := M) (n := k) (m := m)).toLinearMap

private noncomputable def gMulCast' {k m n : ℕ} (h : k + m = n) :
    ⨂[R]^k M →ₗ[R] ⨂[R]^m M →ₗ[R] ⨂[R]^n M :=
  ((gMulBilinear' (R := R) (M := M) k m).compl₂ LinearMap.id).compr₂
    (TensorPower.cast R M h).toLinearMap

private lemma gMulCast'_tprod {k m n : ℕ} (h : k + m = n) (u : Fin k → M) (v : Fin m → M) :
    gMulCast' h (PiTensorProduct.tprod R u) (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R ((Fin.append u v) ∘ Fin.cast h.symm) := by
  change TensorPower.cast R M h
    ((TensorPower.gMul (R := R) (M := M)).mul (PiTensorProduct.tprod R u)
      (PiTensorProduct.tprod R v)) = _
  rw [TensorPower.tprod_mul_tprod, TensorPower.cast_tprod]

/-- Pure tensor word $e_w = e_{w_0} \otimes \dots \otimes e_{w_{m-1}} \in M^{\otimes |w|}$
associated to an `R`-basis `b : Module.Basis ι R M` and a word `w : List ι`. -/
noncomputable def wordBasisTensor (b : Module.Basis ι R M) (w : List ι) : ⨂[R]^w.length M :=
  PiTensorProduct.tprod R (fun r : Fin w.length ↦ b w[r.val])

lemma wordBasisTensor_def (b : Module.Basis ι R M) (w : List ι) :
    wordBasisTensor b w = PiTensorProduct.tprod R (fun r : Fin w.length ↦ b w[r.val]) := rfl

@[simp, grind =] lemma wordBasisTensor_nil (b : Module.Basis ι R M) :
    wordBasisTensor b [] = (TensorPower.gOne (R := R) (M := M)).one := by
  rw [wordBasisTensor_def, TensorPower.gOne_def]
  exact congrArg (PiTensorProduct.tprod R) (funext fun r ↦ Fin.elim0 r)

private noncomputable def levelWordCoord (b : Module.Basis ι R M) (w : List ι) :
    ⨂[R]^w.length M →ₗ[R] R :=
  TensorPower.multilinearMapToDual R M w.length (fun r : Fin w.length ↦ b.coord w[r.val])

@[simp] private lemma levelWordCoord_tprod (b : Module.Basis ι R M) (w : List ι)
    (v : Fin w.length → M) :
    levelWordCoord b w (PiTensorProduct.tprod R v) =
      ∏ r : Fin w.length, b.coord w[r.val] (v r) := by
  simp [levelWordCoord]

/-- `R`-linear word-coordinate functional $a \mapsto a^w$ on `ExtendedTensorAlgebra R M` with
respect to an `R`-basis `b : Module.Basis ι R M`. -/
noncomputable def wordCoordLinearMap (b : Module.Basis ι R M) (w : List ι) :
    ExtendedTensorAlgebra R M →ₗ[R] R where
  toFun a := TensorPower.multilinearMapToDual R M w.length
    (fun r : Fin w.length ↦ b.coord w[r.val]) (a.coeff w.length)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma wordCoordLinearMap_def (b : Module.Basis ι R M) (w : List ι) :
    wordCoordLinearMap b w =
      { toFun := fun a ↦
          TensorPower.multilinearMapToDual R M w.length
            (fun r : Fin w.length ↦ b.coord w[r.val]) (a.coeff w.length)
        map_add' := (wordCoordLinearMap b w).map_add'
        map_smul' := (wordCoordLinearMap b w).map_smul' } := rfl

lemma wordCoordLinearMap_apply (b : Module.Basis ι R M) (w : List ι)
    (a : ExtendedTensorAlgebra R M) :
    wordCoordLinearMap b w a =
      TensorPower.multilinearMapToDual R M w.length
        (fun r : Fin w.length ↦ b.coord w[r.val]) (a.coeff w.length) := rfl

private lemma wordCoordLinearMap_eq_level (b : Module.Basis ι R M) (w : List ι)
    (a : ExtendedTensorAlgebra R M) :
    wordCoordLinearMap b w a = levelWordCoord b w (a.coeff w.length) := rfl

/-- At the empty word `[]`, `wordCoordLinearMap b []` agrees with `counitAlgHom`. -/
@[simp, grind =] theorem wordCoordLinearMap_nil (b : Module.Basis ι R M)
    (a : ExtendedTensorAlgebra R M) :
    wordCoordLinearMap b [] a = a.counitAlgHom := by
  obtain ⟨r, hr⟩ := (TensorPower.algebraMap₀ (R := R) (M := M)).surjective (a.coeff 0)
  rw [wordCoordLinearMap_eq_level, counitAlgHom_apply]
  change levelWordCoord b [] (a.coeff 0) = (TensorPower.algebraMap₀).symm (a.coeff 0)
  rw [← hr, LinearEquiv.symm_apply_apply, TensorPower.algebraMap₀_eq_smul_one, map_smul,
    TensorPower.gOne_def, levelWordCoord_tprod]
  simp

/-- Evaluating `wordCoordLinearMap b []` at `1` gives `1`. -/
theorem wordCoordLinearMap_one_nil (b : Module.Basis ι R M) :
    wordCoordLinearMap b [] (1 : ExtendedTensorAlgebra R M) = 1 := by
  rw [wordCoordLinearMap_nil, map_one]

/-- Evaluating `wordCoordLinearMap b w` at `1` vanishes for every nonempty word `w ≠ []`. -/
@[simp] theorem wordCoordLinearMap_one_of_ne_nil (b : Module.Basis ι R M) {w : List ι}
    (hw : w ≠ []) :
    wordCoordLinearMap b w (1 : ExtendedTensorAlgebra R M) = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hw).ne'
  rw [wordCoordLinearMap_eq_level]
  have h0 : (1 : ExtendedTensorAlgebra R M).coeff w.length = 0 := by rw [hm, coeff_one_succ]
  rw [h0, map_zero]

/-- Evaluating `wordCoordLinearMap b [i]` on a singleton word extracts `b.coord i` of
`a.levelOneLinearMap`. -/
@[simp, grind =] theorem wordCoordLinearMap_singleton (b : Module.Basis ι R M) (i : ι)
    (a : ExtendedTensorAlgebra R M) :
    wordCoordLinearMap b [i] a = b.coord i a.levelOneLinearMap := by
  rw [wordCoordLinearMap_eq_level, levelOneLinearMap_apply]
  let L₁ : ⨂[R]^1 M →ₗ[R] R := levelWordCoord b [i]
  let L₂ : ⨂[R]^1 M →ₗ[R] R := (b.coord i).comp (TauCeti.TensorPower.oneEquiv R M).toLinearMap
  suffices hL : L₁ = L₂ from LinearMap.congr_fun hL (a.coeff 1)
  ext m
  simp only [L₁, L₂, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TauCeti.TensorPower.oneEquiv_tprod]
  simp [levelWordCoord]

private lemma levelWordCoord_gMulCast (b : Module.Basis ι R M) (w : List ι) (k : Fin (w.length + 1))
    (x : ⨂[R]^k.val M) (y : ⨂[R]^(w.length - k.val) M) :
    levelWordCoord b w
        (gMulCast' (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)) x y) =
      levelWordCoord b (w.take k.val)
          (TensorPower.cast R M
            (List.length_take_of_le (Nat.le_of_lt_succ k.isLt)).symm x) *
        levelWordCoord b (w.drop k.val)
          (TensorPower.cast R M List.length_drop.symm y) := by
  let hk_le : k.val ≤ w.length := Nat.le_of_lt_succ k.isLt
  let htake : k.val = (w.take k.val).length := (List.length_take_of_le hk_le).symm
  let hdrop : w.length - k.val = (w.drop k.val).length := List.length_drop.symm
  let L₁ : ⨂[R]^k.val M →ₗ[R] ⨂[R]^(w.length - k.val) M →ₗ[R] R :=
    ((gMulCast' (Nat.add_sub_cancel' hk_le)).compl₂ LinearMap.id).compr₂ (levelWordCoord b w)
  let f₁ : ⨂[R]^k.val M →ₗ[R] R :=
    (levelWordCoord b (w.take k.val)).comp (TensorPower.cast R M htake).toLinearMap
  let f₂ : ⨂[R]^(w.length - k.val) M →ₗ[R] R :=
    (levelWordCoord b (w.drop k.val)).comp (TensorPower.cast R M hdrop).toLinearMap
  let L₂ : ⨂[R]^k.val M →ₗ[R] ⨂[R]^(w.length - k.val) M →ₗ[R] R :=
    (LinearMap.mul R R).comp f₁ |>.compl₂ f₂
  suffices hL : L₁ = L₂ from LinearMap.congr_fun (LinearMap.congr_fun hL x) y
  ext u v
  simp only [L₁, L₂, f₁, f₂, LinearMap.compMultilinearMap_apply, LinearMap.compr₂_apply,
    LinearMap.compl₂_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.mul_apply', gMulCast'_tprod, TensorPower.cast_tprod, levelWordCoord_tprod]
  let e : Fin k.val ⊕ Fin (w.length - k.val) ≃ Fin w.length :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk_le))
  rw [← e.prod_comp, Fintype.prod_sum_type]
  congr 1
  · rw [← (finCongr htake).prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hidx : (e (Sum.inl i)).val = i.val := by simp [e]
    have hget : w[(e (Sum.inl i)).val] = (w.take k.val)[(finCongr htake i).val] := by
      simp [hidx, List.getElem_take]
    have hval : (Fin.append u v ∘ Fin.cast (Nat.add_sub_cancel' hk_le).symm) (e (Sum.inl i)) =
        u i := by
      simp only [Function.comp_apply]
      have hc : Fin.cast (Nat.add_sub_cancel' hk_le).symm (e (Sum.inl i)) =
          Fin.castAdd (w.length - k.val) i := by ext; simp [e]
      rw [hc, Fin.append_left]
    have hval' : (u ∘ Fin.cast htake.symm) (finCongr htake i) = u i :=
      congrArg u (by ext; simp)
    rw [hget, hval, hval']
  · rw [← (finCongr hdrop).prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hidx : (e (Sum.inr j)).val = k.val + j.val := by simp [e]
    have hget : w[(e (Sum.inr j)).val] = (w.drop k.val)[(finCongr hdrop j).val] := by
      simp [hidx, List.getElem_drop]
    have hval : (Fin.append u v ∘ Fin.cast (Nat.add_sub_cancel' hk_le).symm) (e (Sum.inr j)) =
        v j := by
      simp only [Function.comp_apply]
      have hc : Fin.cast (Nat.add_sub_cancel' hk_le).symm (e (Sum.inr j)) =
          Fin.natAdd k.val j := by ext; simp [e]
      rw [hc, Fin.append_right]
    have hval' : (v ∘ Fin.cast hdrop.symm) (finCongr hdrop j) = v j :=
      congrArg v (by ext; simp)
    rw [hget, hval, hval']

/-- **Deconcatenation Convolution Formula**: the `w`-coordinate of a product `a * c` in
`ExtendedTensorAlgebra R M` equals the deconcatenation convolution of the word coordinates of
`a` and `c`. -/
theorem wordCoordLinearMap_mul (b : Module.Basis ι R M) (w : List ι)
    (a c : ExtendedTensorAlgebra R M) :
    wordCoordLinearMap b w (a * c) =
      List.wordConv (fun u ↦ wordCoordLinearMap b u a) (fun v ↦ wordCoordLinearMap b v c) w := by
  have hmul : (a * c).coeff w.length = ∑ k : Fin (w.length + 1),
      gMulCast' (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
        (a.coeff k.val) (c.coeff (w.length - k.val)) := rfl
  rw [wordCoordLinearMap_eq_level, hmul, map_sum, List.wordConv_def, List.sum_map_wordSplits]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [levelWordCoord_gMulCast]
  have hcast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : ∀ m, ⨂[R]^m M),
      TensorPower.cast R M hn (f n₁) = f n₂ := by rintro n₁ _ rfl f; simp
  rw [hcast (List.length_take_of_le (Nat.le_of_lt_succ k.isLt)).symm a.coeff,
    hcast List.length_drop.symm c.coeff]
  rfl

end WordCoordinates

end ExtendedTensorAlgebra

namespace TruncatedTensorAlgebra

section WordCoordinates

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : ℕ}

/-- `R`-linear word-coordinate functional on `TruncatedTensorAlgebra R M N`, equal to the
multilinear dual pairing at `a.coeff ⟨w.length, _⟩` when `w.length ≤ N` and `0` otherwise. -/
noncomputable def wordCoordLinearMap (b : Module.Basis ι R M) (w : List ι) :
    TruncatedTensorAlgebra R M N →ₗ[R] R where
  toFun a :=
    if hw : w.length ≤ N then
      TensorPower.multilinearMapToDual R M w.length
        (fun r : Fin w.length ↦ b.coord w[r.val]) (a.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩)
    else 0
  map_add' _ _ := by split_ifs <;> simp
  map_smul' _ _ := by split_ifs <;> simp

lemma wordCoordLinearMap_def (b : Module.Basis ι R M) (w : List ι) :
    wordCoordLinearMap (N := N) b w =
      { toFun := fun a ↦
          if hw : w.length ≤ N then
            TensorPower.multilinearMapToDual R M w.length
              (fun r : Fin w.length ↦ b.coord w[r.val])
              (a.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩)
          else 0
        map_add' := (wordCoordLinearMap b w).map_add'
        map_smul' := (wordCoordLinearMap b w).map_smul' } := rfl

lemma wordCoordLinearMap_apply (b : Module.Basis ι R M) (w : List ι)
    (a : TruncatedTensorAlgebra R M N) :
    wordCoordLinearMap b w a =
      if hw : w.length ≤ N then
        TensorPower.multilinearMapToDual R M w.length
          (fun r : Fin w.length ↦ b.coord w[r.val])
          (a.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩)
      else 0 := rfl

/-- Compatibility of word coordinates with `ExtendedTensorAlgebra.truncateAlgHom N` for words of
length `≤ N`. -/
@[simp, grind =] theorem wordCoordLinearMap_truncateAlgHom (b : Module.Basis ι R M) {w : List ι}
    (hw : w.length ≤ N) (a : ExtendedTensorAlgebra R M) :
    wordCoordLinearMap b w (a.truncateAlgHom N) =
      ExtendedTensorAlgebra.wordCoordLinearMap b w a := by
  simp [wordCoordLinearMap_apply, ExtendedTensorAlgebra.wordCoordLinearMap_apply, hw]

/-- On words of length `> N`, `TruncatedTensorAlgebra.wordCoordLinearMap` vanishes. -/
@[simp] theorem wordCoordLinearMap_of_lt_length (b : Module.Basis ι R M) {w : List ι}
    (hw : N < w.length) (a : TruncatedTensorAlgebra R M N) :
    wordCoordLinearMap b w a = 0 := by
  simp [wordCoordLinearMap_apply, Nat.not_le_of_gt hw]

end WordCoordinates

end TruncatedTensorAlgebra

namespace ExtendedTensorAlgebra

section FiniteBasisDuality

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The finite-word dual submodule
$T(M^*) = \mathrm{span}_R \{ (\cdot)^w \mid w \in \iota^* \} \subseteq \mathrm{Dual}_R(T((M)))$
generated by all word-coordinate functionals of `b : Module.Basis ι R M`. -/
noncomputable def wordDualSubmodule (b : Module.Basis ι R M) :
    Submodule R (Module.Dual R (ExtendedTensorAlgebra R M)) :=
  Submodule.span R (Set.range (wordCoordLinearMap b))

lemma wordDualSubmodule_def (b : Module.Basis ι R M) :
    wordDualSubmodule b = Submodule.span R (Set.range (wordCoordLinearMap b)) := rfl

/-- Every word-coordinate functional `wordCoordLinearMap b w` belongs to `wordDualSubmodule b`. -/
theorem wordCoordLinearMap_mem_wordDualSubmodule (b : Module.Basis ι R M) (w : List ι) :
    wordCoordLinearMap b w ∈ wordDualSubmodule b :=
  Submodule.subset_span ⟨w, rfl⟩

/-- Left multiplication pullback identity for a single word coordinate:
`(wordCoordLinearMap b w).comp (LinearMap.mulLeft R a) = ∑ k, a^{w.take k} • (·)^{w.drop k}`. -/
theorem wordCoordLinearMap_comp_mulLeft (b : Module.Basis ι R M) (w : List ι)
    (a : ExtendedTensorAlgebra R M) :
    (wordCoordLinearMap b w).comp (LinearMap.mulLeft R a) =
      ∑ k : Fin (w.length + 1),
        (wordCoordLinearMap b (w.take k.val) a) • wordCoordLinearMap b (w.drop k.val) := by
  ext c
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, wordCoordLinearMap_mul,
    List.wordConv_def, List.sum_map_wordSplits, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- Closure of `wordDualSubmodule b` under pullback along left multiplication by any
`a : ExtendedTensorAlgebra R M`. -/
theorem comp_mulLeft_mem_wordDualSubmodule (b : Module.Basis ι R M)
    {ℓ : Module.Dual R (ExtendedTensorAlgebra R M)} (hℓ : ℓ ∈ wordDualSubmodule b)
    (a : ExtendedTensorAlgebra R M) :
    ℓ.comp (LinearMap.mulLeft R a) ∈ wordDualSubmodule b := by
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w, rfl⟩
    rw [wordCoordLinearMap_comp_mulLeft]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (wordCoordLinearMap_mem_wordDualSubmodule b _)
  | zero => simp
  | add x y _ _ hx hy => simpa only [LinearMap.add_comp] using Submodule.add_mem _ hx hy
  | smul r x _ hx => simpa only [LinearMap.smul_comp] using Submodule.smul_mem _ r hx

private lemma levelWordCoord_eq_basis_repr (b : Module.Basis ι R M) (n : ℕ) (v : Fin n → ι)
    (x : ⨂[R]^n M) :
    TensorPower.multilinearMapToDual R M n (fun r : Fin n ↦ b.coord (v r)) x =
      (Basis.piTensorProduct (fun _ : Fin n ↦ b)).repr x v := by
  let L₁ : ⨂[R]^n M →ₗ[R] R :=
    TensorPower.multilinearMapToDual R M n (fun r : Fin n ↦ b.coord (v r))
  let L₂ : ⨂[R]^n M →ₗ[R] R :=
    (FunLike.evalLinearMap R _ v).comp (Basis.piTensorProduct (fun _ : Fin n ↦ b)).repr.toLinearMap
  suffices hL : L₁ = L₂ from LinearMap.congr_fun hL x
  ext m
  simp [L₁, L₂, Module.Basis.coord_apply]

section Synthesis

/-- Word-series synthesis `R`-linear map $\Psi_b : (\iota^* \to R) \toₗ[R] T((M))$ sending a word
functional `f` to the formal tensor series with degree-`n` component
$\sum_{u \in \iota^n} f(\overline{u})\, \bigotimes_{r=0}^{n-1} b(u_r)$. -/
noncomputable def ofWordFun [Fintype ι] (b : Module.Basis ι R M) :
    (List ι → R) →ₗ[R] ExtendedTensorAlgebra R M where
  toFun f :=
    ⟨fun n ↦ ∑ u : Fin n → ι, f (List.ofFn u) • PiTensorProduct.tprod R (fun r ↦ b (u r))⟩
  map_add' f g := by
    ext n; simp only [coeff_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    ext n; simp only [coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
      Finset.smul_sum]

lemma ofWordFun_def [Fintype ι] (b : Module.Basis ι R M) (f : List ι → R) :
    ofWordFun b f =
      ⟨fun n ↦ ∑ u : Fin n → ι, f (List.ofFn u) • PiTensorProduct.tprod R (fun r ↦ b (u r))⟩ := rfl

@[simp, grind =] lemma coeff_ofWordFun [Fintype ι] (b : Module.Basis ι R M) (f : List ι → R)
    (n : ℕ) :
    (ofWordFun b f).coeff n =
      ∑ u : Fin n → ι, f (List.ofFn u) • PiTensorProduct.tprod R (fun r ↦ b (u r)) := rfl

/-- Right inverse identity: evaluating the `w`-coordinate of `ofWordFun b f` recovers `f w`. -/
@[simp, grind =] theorem wordCoordLinearMap_ofWordFun [Fintype ι] (b : Module.Basis ι R M)
    (f : List ι → R) (w : List ι) :
    wordCoordLinearMap b w (ofWordFun b f) = f w := by
  classical
  let u₀ : Fin w.length → ι := fun r ↦ w[r.val]
  rw [wordCoordLinearMap_apply, coeff_ofWordFun]
  change TensorPower.multilinearMapToDual R M w.length (fun r ↦ b.coord (u₀ r)) _ = f w
  rw [levelWordCoord_eq_basis_repr b w.length u₀]
  change (FunLike.evalLinearMap R _ u₀).comp
    (Basis.piTensorProduct (fun _ : Fin w.length ↦ b)).repr.toLinearMap _ = f w
  rw [map_sum, Fintype.sum_eq_single u₀]
  · have hbasis : PiTensorProduct.tprod R (fun r : Fin w.length ↦ b (u₀ r)) =
        Basis.piTensorProduct (fun _ : Fin w.length ↦ b) u₀ := by simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul, hbasis,
      Module.Basis.repr_self, FunLike.evalLinearMap_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
    exact congrArg f (List.ofFn_getElem (xs := w))
  · intro u hu
    have hbasis : PiTensorProduct.tprod R (fun r : Fin w.length ↦ b (u r)) =
        Basis.piTensorProduct (fun _ : Fin w.length ↦ b) u := by simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul, hbasis,
      Module.Basis.repr_self, FunLike.evalLinearMap_apply]
    rw [Finsupp.single_eq_of_ne hu.symm, smul_zero]

/-- Left inverse expansion identity: synthesizing the word coordinates of `a` recovers `a`. -/
theorem ofWordFun_wordCoordLinearMap [Fintype ι] (b : Module.Basis ι R M)
    (a : ExtendedTensorAlgebra R M) :
    ofWordFun b (fun w ↦ wordCoordLinearMap b w a) = a := by
  ext n
  rw [coeff_ofWordFun]
  let B := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  conv_rhs => rw [← B.sum_repr (a.coeff n)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hb : PiTensorProduct.tprod R (fun r : Fin n ↦ b (u r)) = B u := by simp [B]
  rw [hb]; congr 1
  rw [wordCoordLinearMap_apply]
  have hEq :
      ∀ (w : List ι) (hw : w.length = n)
        (hu : ∀ r : Fin w.length, w[r.val] = u (Fin.cast hw r)),
        TensorPower.multilinearMapToDual R M w.length
          (fun r ↦ b.coord w[r.val]) (a.coeff w.length) = B.repr (a.coeff n) u := by
    rintro w rfl hu
    have hfun : (fun r : Fin w.length ↦ b.coord w[r.val]) = fun r ↦ b.coord (u r) := by
      funext r; simp [hu r]
    rw [hfun]; exact levelWordCoord_eq_basis_repr b w.length u (a.coeff w.length)
  exact hEq (List.ofFn u) List.length_ofFn fun r ↦ by
    simp only [List.getElem_ofFn]; exact congrArg u (by ext; simp)

/-- Word-coordinate linear equivalence `(ExtendedTensorAlgebra R M) ≃ₗ[R] (List ι → R)` induced by a
finite `R`-basis `b : Module.Basis ι R M`. -/
noncomputable def wordCoordLinearEquiv [Fintype ι] (b : Module.Basis ι R M) :
    ExtendedTensorAlgebra R M ≃ₗ[R] (List ι → R) :=
  LinearEquiv.ofLinearMap
    { toFun a w := wordCoordLinearMap b w a
      map_add' a c := funext fun w ↦ (wordCoordLinearMap b w).map_add a c
      map_smul' r a := funext fun w ↦ (wordCoordLinearMap b w).map_smul r a }
    (ofWordFun b)
    (LinearMap.ext fun f ↦ funext (wordCoordLinearMap_ofWordFun b f))
    (LinearMap.ext (ofWordFun_wordCoordLinearMap b))

@[simp, grind =] lemma wordCoordLinearEquiv_apply [Fintype ι] (b : Module.Basis ι R M)
    (a : ExtendedTensorAlgebra R M) (w : List ι) :
    wordCoordLinearEquiv b a w = wordCoordLinearMap b w a := rfl

@[simp, grind =] lemma wordCoordLinearEquiv_symm_apply [Fintype ι] (b : Module.Basis ι R M)
    (f : List ι → R) :
    (wordCoordLinearEquiv b).symm f = ofWordFun b f := rfl

/-- Word-coordinate extensionality: for a finite `R`-basis `b`, two formal tensor series agree if
and only if all of their word coordinates agree. -/
theorem ext_wordCoord_iff [Finite ι] (b : Module.Basis ι R M) {a c : ExtendedTensorAlgebra R M} :
    a = c ↔ ∀ w : List ι, wordCoordLinearMap b w a = wordCoordLinearMap b w c := by
  cases nonempty_fintype ι
  exact ⟨fun h _ ↦ h ▸ rfl, fun h ↦ (wordCoordLinearEquiv b).injective (funext h)⟩

/-- Point separation by `wordDualSubmodule b`: if every functional `ℓ ∈ wordDualSubmodule b` takes
the same value on `a` and `c`, then `a = c`. -/
theorem eq_of_forall_mem_wordDualSubmodule [Finite ι] (b : Module.Basis ι R M)
    {a c : ExtendedTensorAlgebra R M}
    (h : ∀ ℓ ∈ wordDualSubmodule b, ℓ a = ℓ c) : a = c :=
  (ext_wordCoord_iff b).mpr fun w ↦ h (wordCoordLinearMap b w)
    (wordCoordLinearMap_mem_wordDualSubmodule b w)

end Synthesis

end FiniteBasisDuality

end ExtendedTensorAlgebra

namespace TruncatedTensorAlgebra

section CoordinateComparison

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Coordinate `R`-linear isomorphism between `TruncatedTensorAlgebra R M N` and
`TruncatedTensor R ι N` with respect to a finite `R`-basis `b : Module.Basis ι R M`. -/
noncomputable def coordLinearEquiv [Fintype ι] (b : Module.Basis ι R M) (N : ℕ) :
    TruncatedTensorAlgebra R M N ≃ₗ[R] TruncatedTensor R ι N where
  toFun a := ⟨fun j u ↦ wordCoordLinearMap b (List.ofFn u) a⟩
  invFun S :=
    ⟨fun j ↦ ∑ u : Fin j.val → ι, S.coeff j u • PiTensorProduct.tprod R (fun r ↦ b (u r))⟩
  map_add' a c := by ext j u; exact (wordCoordLinearMap b (List.ofFn u)).map_add a c
  map_smul' r a := by ext j u; exact (wordCoordLinearMap b (List.ofFn u)).map_smul r a
  left_inv a := by
    ext j
    have hpad : a = (a.zeroPad).truncateAlgHom N := (truncate_zeroPad_eq a).symm
    have hexp := congrArg (fun x ↦ x.coeff j.val)
      (ExtendedTensorAlgebra.ofWordFun_wordCoordLinearMap b a.zeroPad)
    simp only [ExtendedTensorAlgebra.coeff_ofWordFun, coeff_zeroPad_of_le] at hexp
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hexp
    have hlen : (List.ofFn u).length ≤ N := by simp; omega
    change wordCoordLinearMap b (List.ofFn u) a • _ = _
    conv_lhs => rw [hpad]
    rw [wordCoordLinearMap_truncateAlgHom b hlen]
  right_inv S := by
    ext j u
    let f : List ι → R := S.evalWord
    have hlen : (List.ofFn u).length ≤ N := by simp; omega
    let T : TruncatedTensorAlgebra R M N :=
      ⟨fun i ↦ ∑ v : Fin i.val → ι, S.coeff i v • PiTensorProduct.tprod R (fun r ↦ b (v r))⟩
    change wordCoordLinearMap b (List.ofFn u) T = S.coeff j u
    rw [wordCoordLinearMap_apply, dite_eq_left hlen]
    have hT : T.coeff ⟨(List.ofFn u).length, Nat.lt_succ_of_le hlen⟩ =
        (ExtendedTensorAlgebra.ofWordFun b f).coeff (List.ofFn u).length := by
      change (∑ v : Fin (List.ofFn u).length → ι, _) = _
      rw [ExtendedTensorAlgebra.coeff_ofWordFun]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hev : f (List.ofFn v) = S.coeff ⟨(List.ofFn u).length, Nat.lt_succ_of_le hlen⟩ v := by
        simpa only [Fin.eta] using S.evalWord_ofFn_of_le hlen v
      rw [hev]
    rw [hT, ← ExtendedTensorAlgebra.wordCoordLinearMap_apply,
      ExtendedTensorAlgebra.wordCoordLinearMap_ofWordFun]
    simpa only [Fin.eta] using S.evalWord_ofFn_of_le (Nat.le_of_lt_succ j.isLt) u

/-- Canonical `R`-algebra isomorphism
$\Theta_{b, N} : T^{(N)}(M) \xrightarrow{\sim} T^{\le N}(R^\iota)$ sending
`a : TruncatedTensorAlgebra R M N` to its coordinate tensor array with respect to a finite
`R`-basis `b : Module.Basis ι R M`. -/
noncomputable def algEquivTruncatedTensor [Fintype ι] (b : Module.Basis ι R M) (N : ℕ) :
    TruncatedTensorAlgebra R M N ≃ₐ[R] TruncatedTensor R ι N :=
  AlgEquiv.ofLinearEquiv (coordLinearEquiv b N)
    (fun a c ↦ by
      ext j u
      have hj_le : j.val ≤ N := Nat.le_of_lt_succ j.isLt
      have hlen : (List.ofFn u).length ≤ N := by simp; omega
      have heval :
          ∀ x : TruncatedTensorAlgebra R M N, ∀ w : List ι, w.length ≤ N →
            (coordLinearEquiv b N x).evalWord w =
              ExtendedTensorAlgebra.wordCoordLinearMap b w x.zeroPad := by
        intro x w hw
        rw [TruncatedTensor.evalWord_of_length_le _ hw]
        change wordCoordLinearMap b (List.ofFn fun r : Fin w.length ↦ w[r.val]) x = _
        rw [List.ofFn_getElem]
        conv_lhs => rw [(truncate_zeroPad_eq x).symm]
        exact wordCoordLinearMap_truncateAlgHom b hw x.zeroPad
      have hprod_pad : a * c = (a.zeroPad * c.zeroPad).truncateAlgHom N := by
        ext m; exact coeff_mul_eq_zeroPad a c m
      have hLHS : (coordLinearEquiv b N (a * c)).coeff j u =
          ExtendedTensorAlgebra.wordCoordLinearMap b (List.ofFn u) (a.zeroPad * c.zeroPad) := by
        change wordCoordLinearMap b (List.ofFn u) (a * c) = _
        rw [hprod_pad, wordCoordLinearMap_truncateAlgHom b hlen]
      have hRHS : ((coordLinearEquiv b N a) * (coordLinearEquiv b N c)).coeff j u =
          List.wordConv (coordLinearEquiv b N a).evalWord
            (coordLinearEquiv b N c).evalWord (List.ofFn u) := by
        have hm := TruncatedTensor.evalWord_mul_of_length_le
          (coordLinearEquiv b N a) (coordLinearEquiv b N c) hlen
        have hof := ((coordLinearEquiv b N a) *
          (coordLinearEquiv b N c)).evalWord_ofFn_of_le hj_le u
        exact hof.symm.trans hm
      rw [hLHS, hRHS, ExtendedTensorAlgebra.wordCoordLinearMap_mul,
        List.wordConv_def, List.wordConv_def]
      refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
      have hsplit := List.append_eq_of_mem_wordSplits hp
      have hp1 : p.1.length ≤ N := by have := congrArg List.length hsplit; simp at this; omega
      have hp2 : p.2.length ≤ N := by have := congrArg List.length hsplit; simp at this; omega
      rw [heval a p.1 hp1, heval c p.2 hp2])

@[simp, grind =] lemma coeff_algEquivTruncatedTensor [Fintype ι] (b : Module.Basis ι R M) (N : ℕ)
    (a : TruncatedTensorAlgebra R M N) (j : Fin (N + 1)) (u : Fin j.val → ι) :
    (algEquivTruncatedTensor b N a).coeff j u = wordCoordLinearMap b (List.ofFn u) a := rfl

@[simp, grind =] lemma coeff_algEquivTruncatedTensor_symm [Fintype ι] (b : Module.Basis ι R M)
    (N : ℕ) (S : TruncatedTensor R ι N) (j : Fin (N + 1)) :
    ((algEquivTruncatedTensor b N).symm S).coeff j =
      ∑ u : Fin j.val → ι, S.coeff j u • PiTensorProduct.tprod R (fun r ↦ b (u r)) := rfl

end CoordinateComparison

end TruncatedTensorAlgebra

/-! ### 2. Separated Projective Tensor Norms and Locally Convex Product Topologies -/

/-- Canonical `ℝ`-basis `(e₀, …, e_{d-1})` of `EuclideanSpace ℝ (Fin d)` underlying
`EuclideanSpace.basisFun (Fin d) ℝ`. -/
noncomputable abbrev EuclideanSpace.stdBasis (d : ℕ) :
    Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

namespace ExtendedTensorAlgebra

/-- Separated `NormedAddCommGroup` structure on the `n`-th algebraic tensor power
`⨂[ℝ]^n (EuclideanSpace ℝ (Fin d))` whose underlying `SeminormedAddCommGroup` is definitionally
`PiTensorProduct.projectiveSeminorm`. -/
noncomputable scoped instance instNormedAddCommGroupTensorPowerEuclidean (d n : ℕ) :
    NormedAddCommGroup (⨂[ℝ]^n (EuclideanSpace ℝ (Fin d))) :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ by
    let b := EuclideanSpace.stdBasis d
    let B := Basis.piTensorProduct (fun _ : Fin n ↦ b)
    refine B.ext_elem fun u ↦ ?_
    let f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ :=
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
        (fun k ↦ EuclideanSpace.proj (u k))
    have hle := PiTensorProduct.norm_eval_le_projectiveSeminorm f x
    rw [hx, mul_zero, norm_le_zero_iff] at hle
    let L₁ : (⨂[ℝ]^n (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ] ℝ :=
      (FunLike.evalLinearMap ℝ _ u).comp B.repr.toLinearMap
    have hL : L₁ = PiTensorProduct.lift f.toMultilinearMap := by
      refine B.ext fun v ↦ ?_
      simp [L₁, B, b, f, Fintype.prod_ite_zero, ← funext_iff]
    simpa [L₁] using (LinearMap.congr_fun hL x).trans hle

end ExtendedTensorAlgebra

open scoped ExtendedTensorAlgebra

namespace TensorPower

/-- `TensorPower.cast` preserves the projective tensor norm on any seminormed vector space `E`. -/
theorem norm_cast_eq {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {m n : ℕ} (h : m = n) (x : ⨂[𝕜]^m E) :
    ‖TensorPower.cast 𝕜 E h x‖ = ‖x‖ := by subst h; simp

/-- Submultiplicativity of the projective tensor seminorm under graded tensor concatenation
`(x, y) ↦ GradedMonoid.GMul.mul x y` on `⨂[𝕜]^k E × ⨂[𝕜]^m E`. -/
theorem norm_gMul_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (k m : ℕ) (x : ⨂[𝕜]^k E) (y : ⨂[𝕜]^m E) :
    ‖(TensorPower.gMul (R := 𝕜) (M := E)).mul x y‖ ≤ ‖x‖ * ‖y‖ := by
  let pE : ∀ _ : Fin k, Seminorm 𝕜 E := fun _ ↦ normSeminorm 𝕜 E
  let qE : ∀ _ : Fin m, Seminorm 𝕜 E := fun _ ↦ normSeminorm 𝕜 E
  let rE : ∀ _ : Fin (k + m), Seminorm 𝕜 E := fun _ ↦ normSeminorm 𝕜 E
  let bil : ⨂[𝕜]^k E →ₗ[𝕜] ⨂[𝕜]^m E →ₗ[𝕜] ⨂[𝕜]^(k + m) E :=
    (TensorProduct.mk 𝕜 (⨂[𝕜]^k E) (⨂[𝕜]^m E)).compr₂
      (TensorPower.mulEquiv (R := 𝕜) (M := E) (n := k) (m := m)).toLinearMap
  have hpure : ∀ (u : Fin k → E) (v : Fin m → E),
      ‖bil (PiTensorProduct.tprod 𝕜 u) (PiTensorProduct.tprod 𝕜 v)‖ ≤
        (∏ i, ‖u i‖) * ∏ j, ‖v j‖ := by
    intro u v
    have heq : bil (PiTensorProduct.tprod 𝕜 u) (PiTensorProduct.tprod 𝕜 v) =
        PiTensorProduct.tprod 𝕜 (Fin.append u v) :=
      TensorPower.tprod_mul_tprod (R := 𝕜) (M := E) u v
    rw [heq]
    refine (PiTensorProduct.projectiveSeminorm_tprod_le (Fin.append u v)).trans ?_
    let e : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
    rw [← e.prod_comp, Fintype.prod_sum_type]
    refine le_of_eq (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
      (Finset.prod_congr rfl fun j _ ↦ ?_))
    · simp [e]
    · simp [e]
  have hstep1 : ∀ (u : Fin k → E) (y' : ⨂[𝕜]^m E),
      (PiTensorProduct.projectiveSeminormOf rE) (bil (PiTensorProduct.tprod 𝕜 u) y') ≤
        (∏ i, ‖u i‖) * (PiTensorProduct.projectiveSeminormOf qE) y' := by
    intro u y'
    let M_u : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin m ↦ E) (⨂[𝕜]^(k + m) E) :=
      PiTensorProduct.lift.symm (bil (PiTensorProduct.tprod 𝕜 u))
    have hMu : bil (PiTensorProduct.tprod 𝕜 u) = PiTensorProduct.lift M_u :=
      (PiTensorProduct.lift.apply_symm_apply _).symm
    rw [hMu]
    refine PiTensorProduct.seminorm_lift_le qE
      (PiTensorProduct.projectiveSeminormOf rE) M_u (by positivity) (fun v ↦ ?_) y'
    have happ : M_u v = bil (PiTensorProduct.tprod 𝕜 u) (PiTensorProduct.tprod 𝕜 v) := by
      simp [M_u]
    rw [happ, PiTensorProduct.projectiveSeminormOf_normSeminorm]
    exact hpure u v
  let G_y : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin k ↦ E) (⨂[𝕜]^(k + m) E) :=
    PiTensorProduct.lift.symm (bil.flip y)
  have hGy : bil x y = PiTensorProduct.lift G_y x := by
    have hfl : bil.flip y = PiTensorProduct.lift G_y :=
      (PiTensorProduct.lift.apply_symm_apply _).symm
    exact LinearMap.congr_fun hfl x
  have hstep2 := PiTensorProduct.seminorm_lift_le pE
    (PiTensorProduct.projectiveSeminormOf rE) G_y (apply_nonneg _ y)
    (fun u ↦ by
      have happ : G_y u = bil (PiTensorProduct.tprod 𝕜 u) y := by simp [G_y]
      rw [happ, mul_comm]
      exact hstep1 u y) x
  have hbil_eq : bil x y = (TensorPower.gMul (R := 𝕜) (M := E)).mul x y := rfl
  rw [← hGy, hbil_eq, PiTensorProduct.projectiveSeminormOf_normSeminorm,
    PiTensorProduct.projectiveSeminormOf_normSeminorm,
    PiTensorProduct.projectiveSeminormOf_normSeminorm] at hstep2
  simpa only [coe_normSeminorm, mul_comm ‖y‖ ‖x‖] using hstep2

/-- Joint continuity of graded tensor concatenation `(x, y) ↦ GradedMonoid.GMul.mul x y` for the
projective tensor seminorm. -/
theorem continuous_gMul {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (k m : ℕ) :
    Continuous (fun p : (⨂[𝕜]^k E) × (⨂[𝕜]^m E) ↦
      (TensorPower.gMul (R := 𝕜) (M := E)).mul p.1 p.2) := by
  let bil : ⨂[𝕜]^k E →ₗ[𝕜] ⨂[𝕜]^m E →ₗ[𝕜] ⨂[𝕜]^(k + m) E :=
    (TensorProduct.mk 𝕜 (⨂[𝕜]^k E) (⨂[𝕜]^m E)).compr₂
      (TensorPower.mulEquiv (R := 𝕜) (M := E) (n := k) (m := m)).toLinearMap
  let B : ⨂[𝕜]^k E →L[𝕜] ⨂[𝕜]^m E →L[𝕜] ⨂[𝕜]^(k + m) E :=
    LinearMap.mkContinuous₂ bil 1 fun x y ↦ by
      rw [_root_.one_mul]; exact norm_gMul_le k m x y
  have heq : (fun p : (⨂[𝕜]^k E) × (⨂[𝕜]^m E) ↦
      (TensorPower.gMul (R := 𝕜) (M := E)).mul p.1 p.2) =
      Function.uncurry fun x y ↦ B x y := by
    funext ⟨x, y⟩; rfl
  rw [heq]
  exact B.continuous₂

/-- Continuity of `TensorPower.cast` for the projective tensor seminorm. -/
theorem continuous_cast {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {m n : ℕ} (h : m = n) :
    Continuous (TensorPower.cast 𝕜 E h) := by
  subst h; rw [TensorPower.cast_refl]; exact continuous_id

/-- Continuity of homogeneous tensor concatenation composed with `TensorPower.cast`. -/
theorem continuous_castMul {X 𝕜 E : Type*} [TopologicalSpace X] [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {k m n : ℕ} (h : k + m = n)
    {f : X → ⨂[𝕜]^k E} {g : X → ⨂[𝕜]^m E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ TensorPower.cast 𝕜 E h
      ((TensorPower.gMul (R := 𝕜) (M := E)).mul (f x) (g x))) := by
  subst h
  let bil : ⨂[𝕜]^k E →ₗ[𝕜] ⨂[𝕜]^m E →ₗ[𝕜] ⨂[𝕜]^(k + m) E :=
    (TensorProduct.mk 𝕜 (⨂[𝕜]^k E) (⨂[𝕜]^m E)).compr₂
      (TensorPower.mulEquiv (R := 𝕜) (M := E) (n := k) (m := m)).toLinearMap
  let B : ⨂[𝕜]^k E →L[𝕜] ⨂[𝕜]^m E →L[𝕜] ⨂[𝕜]^(k + m) E :=
    LinearMap.mkContinuous₂ bil 1 fun x y ↦ by
      rw [_root_.one_mul]; exact norm_gMul_le k m x y
  have heq : (fun x ↦ TensorPower.cast 𝕜 E (rfl : k + m = k + m)
      ((TensorPower.gMul (R := 𝕜) (M := E)).mul (f x) (g x))) =
      fun x ↦ B (f x) (g x) := by
    funext x
    rw [TensorPower.cast_refl, LinearEquiv.refl_apply]
    rfl
  rw [heq]
  exact B.continuous₂.comp₂ hf hg

end TensorPower

namespace ExtendedTensorAlgebra

section GeneralTopology

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Product topology on `ExtendedTensorAlgebra R M` induced by `coeff : T((M)) → ∀ n, ⨂[R]^n M`. -/
instance instTopologicalSpace [∀ n, TopologicalSpace (⨂[R]^n M)] :
    TopologicalSpace (ExtendedTensorAlgebra R M) :=
  TopologicalSpace.induced coeff inferInstance

/-- Product uniformity on `ExtendedTensorAlgebra R M` pulled back along `coeff`, whose underlying
topology is definitionally `ExtendedTensorAlgebra.instTopologicalSpace`. -/
instance instUniformSpace [∀ n, UniformSpace (⨂[R]^n M)] :
    UniformSpace (ExtendedTensorAlgebra R M) :=
  UniformSpace.comap coeff inferInstance

lemma coeff_injective :
    Function.Injective (coeff : ExtendedTensorAlgebra R M → ∀ n, ⨂[R]^n M) :=
  fun _ _ h ↦ ExtendedTensorAlgebra.ext h

lemma isInducing_coeff [∀ n, TopologicalSpace (⨂[R]^n M)] :
    Topology.IsInducing (coeff : ExtendedTensorAlgebra R M → ∀ n, ⨂[R]^n M) := ⟨rfl⟩

@[continuity, fun_prop]
theorem continuous_coeff [∀ n, TopologicalSpace (⨂[R]^n M)] (n : ℕ) :
    Continuous (fun a : ExtendedTensorAlgebra R M ↦ a.coeff n) :=
  (continuous_apply n).comp isInducing_coeff.continuous

theorem continuous_iff_continuous_coeff {X : Type*} [TopologicalSpace X]
    [∀ n, TopologicalSpace (⨂[R]^n M)] {f : X → ExtendedTensorAlgebra R M} :
    Continuous f ↔ ∀ n : ℕ, Continuous (fun x ↦ (f x).coeff n) := by
  rw [isInducing_coeff.continuous_iff, continuous_pi_iff]
  rfl

/-- Linear equivalence `(ExtendedTensorAlgebra R M) ≃ₗ[R] ∀ n, ⨂[R]^n M` given by `coeff`. -/
def coeffLinearEquiv : ExtendedTensorAlgebra R M ≃ₗ[R] ∀ n : ℕ, ⨂[R]^n M where
  toFun := coeff
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instContinuousAdd [∀ n, TopologicalSpace (⨂[R]^n M)] [∀ n, ContinuousAdd (⨂[R]^n M)] :
    ContinuousAdd (ExtendedTensorAlgebra R M) :=
  isInducing_coeff.continuousAdd coeffLinearEquiv.toAddMonoidHom

instance instContinuousSMul [TopologicalSpace R] [∀ n, TopologicalSpace (⨂[R]^n M)]
    [∀ n, ContinuousSMul R (⨂[R]^n M)] :
    ContinuousSMul R (ExtendedTensorAlgebra R M) :=
  isInducing_coeff.continuousSMul continuous_id rfl

theorem locallyConvexSpace_of_coeff {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [∀ n, Module 𝕜 (⨂[R]^n M)] [Module 𝕜 (ExtendedTensorAlgebra R M)]
    [∀ n, TopologicalSpace (⨂[R]^n M)] [∀ n, LocallyConvexSpace 𝕜 (⨂[R]^n M)]
    (hsmul : ∀ (c : 𝕜) (a : ExtendedTensorAlgebra R M) (n : ℕ), (c • a).coeff n = c • a.coeff n) :
    LocallyConvexSpace 𝕜 (ExtendedTensorAlgebra R M) :=
  let f : ExtendedTensorAlgebra R M →ₗ[𝕜] ∀ n, ⨂[R]^n M :=
    { toFun := coeff, map_add' := fun _ _ ↦ rfl, map_smul' := fun c a ↦ funext (hsmul c a) }
  Topology.IsInducing.locallyConvexSpace (f := f) isInducing_coeff

end GeneralTopology

section RingTopology

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

instance instIsTopologicalAddGroup [∀ n, TopologicalSpace (⨂[R]^n M)]
    [∀ n, IsTopologicalAddGroup (⨂[R]^n M)] :
    IsTopologicalAddGroup (ExtendedTensorAlgebra R M) :=
  isInducing_coeff.isTopologicalAddGroup coeffLinearEquiv.toAddMonoidHom

end RingTopology

section EuclideanTopology

/-- Locally convex space instance over `ℝ` on
`ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
instance instLocallyConvexSpaceEuclidean (d : ℕ) :
    LocallyConvexSpace ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
  locallyConvexSpace_of_coeff fun _ _ _ ↦ rfl

/-- Continuity of graded Cauchy multiplication on
`ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
instance instContinuousMulEuclidean (d : ℕ) :
    ContinuousMul (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) where
  continuous_mul :=
    continuous_iff_continuous_coeff.mpr fun n ↦
      continuous_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun k _ ↦
        TensorPower.continuous_castMul (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
          ((continuous_coeff k.val).comp continuous_fst)
          ((continuous_coeff (n - k.val)).comp continuous_snd)

/-- `ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))` is a topological ring. -/
instance instIsTopologicalRingEuclidean (d : ℕ) :
    IsTopologicalRing (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) where
  continuous_add := continuous_add
  continuous_mul := continuous_mul
  continuous_neg := continuous_neg

/-- Continuity of the counit homomorphism `counitAlgHom` on
`ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
@[continuity, fun_prop]
theorem continuous_counitAlgHom (d : ℕ) :
    Continuous (counitAlgHom :
      ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) →ₐ[ℝ] ℝ) := by
  have hlin :
      (⇑(counitAlgHom : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) →ₐ[ℝ] ℝ)) =
        (TensorPower.algebraMap₀ (R := ℝ)
          (M := EuclideanSpace ℝ (Fin d))).symm.toLinearMap ∘ fun a ↦ a.coeff 0 := rfl
  rw [hlin]
  have : FiniteDimensional ℝ (⨂[ℝ]^0 (EuclideanSpace ℝ (Fin d))) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun _ : Fin 0 ↦ EuclideanSpace.stdBasis d)
  exact LinearMap.continuous_of_finiteDimensional _ |>.comp (continuous_coeff 0)

/-- Continuity of the level-`1` projection `levelOneLinearMap` on
`ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
@[continuity, fun_prop]
theorem continuous_levelOneLinearMap (d : ℕ) :
    Continuous (levelOneLinearMap :
      ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have hlin :
      (⇑(levelOneLinearMap :
        ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
        (TauCeti.TensorPower.oneEquiv ℝ (EuclideanSpace ℝ (Fin d))).toLinearMap ∘
          fun a ↦ a.coeff 1 := rfl
  rw [hlin]
  have : FiniteDimensional ℝ (⨂[ℝ]^1 (EuclideanSpace ℝ (Fin d))) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun _ : Fin 1 ↦ EuclideanSpace.stdBasis d)
  exact LinearMap.continuous_of_finiteDimensional _ |>.comp (continuous_coeff 1)

/-- Continuity of the counit-`1` inverse map `invOfCounitOne` on
`ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
@[continuity, fun_prop]
theorem continuous_invOfCounitOne (d : ℕ) :
    Continuous (invOfCounitOne :
      ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) →
        ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) := by
  rw [continuous_iff_continuous_coeff]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · have h0 : (fun a : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) ↦
          a.invOfCounitOne.coeff 0) = fun _ ↦ (TensorPower.gOne).one :=
        funext coeff_invOfCounitOne_zero
      rw [h0]
      exact continuous_const
    · have hsucc : (fun a : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) ↦
          a.invOfCounitOne.coeff (m + 1)) =
          fun a ↦ (-1 : ℝ) • ∑ k : Fin (m + 1),
            TensorPower.cast ℝ (EuclideanSpace ℝ (Fin d))
              (by omega : k.val + (m + 1 - k.val) = m + 1)
              ((TensorPower.gMul).mul (a.invOfCounitOne.coeff k.val)
                (a.coeff (m + 1 - k.val))) :=
        funext fun a ↦ coeff_invOfCounitOne_succ a m
      rw [hsucc]
      exact Continuous.const_smul
        (continuous_finsetSum (Finset.univ : Finset (Fin (m + 1))) fun k _ ↦
          TensorPower.continuous_castMul (by omega : k.val + (m + 1 - k.val) = m + 1)
            (ih k.val k.isLt) (continuous_coeff (m + 1 - k.val)))
        (-1 : ℝ)

/-- Countable-product `MetricSpace` structure on
`ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))` whose uniformity and topology are
definitionally the product uniformity and product topology. -/
noncomputable instance instMetricSpaceEuclidean (d : ℕ) :
    MetricSpace (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
  MetricSpace.induced coeff coeff_injective PiCountable.metricSpace

theorem dist_euclidean_eq (d : ℕ)
    (a c : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :
    dist a c = ∑' n : ℕ, min (2⁻¹ ^ Encodable.encode n) ‖a.coeff n - c.coeff n‖ := by
  change @Dist.dist _ PiCountable.metricSpace.toDist a.coeff c.coeff = _
  simp only [PiCountable.dist_eq_tsum, dist_eq_norm]

end EuclideanTopology

end ExtendedTensorAlgebra

namespace TruncatedTensorAlgebra

section GeneralTopology

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : ℕ}

/-- Product topology on `TruncatedTensorAlgebra R M N` induced by `coeff`. -/
instance instTopologicalSpace [∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)] :
    TopologicalSpace (TruncatedTensorAlgebra R M N) :=
  TopologicalSpace.induced coeff inferInstance

/-- Product uniformity on `TruncatedTensorAlgebra R M N` pulled back along `coeff`. -/
instance instUniformSpace [∀ n : Fin (N + 1), UniformSpace (⨂[R]^n.val M)] :
    UniformSpace (TruncatedTensorAlgebra R M N) :=
  UniformSpace.comap coeff inferInstance

lemma coeff_injective :
    Function.Injective (coeff : TruncatedTensorAlgebra R M N → ∀ n : Fin (N + 1), ⨂[R]^n.val M) :=
  fun _ _ h ↦ TruncatedTensorAlgebra.ext h

lemma isInducing_coeff [∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)] :
    Topology.IsInducing
      (coeff : TruncatedTensorAlgebra R M N → ∀ n : Fin (N + 1), ⨂[R]^n.val M) := ⟨rfl⟩

@[continuity, fun_prop]
theorem continuous_coeff [∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)] (n : Fin (N + 1)) :
    Continuous (fun a : TruncatedTensorAlgebra R M N ↦ a.coeff n) :=
  (continuous_apply n).comp isInducing_coeff.continuous

theorem continuous_iff_continuous_coeff {X : Type*} [TopologicalSpace X]
    [∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)]
    {f : X → TruncatedTensorAlgebra R M N} :
    Continuous f ↔ ∀ n : Fin (N + 1), Continuous (fun x ↦ (f x).coeff n) := by
  rw [isInducing_coeff.continuous_iff, continuous_pi_iff]
  rfl

/-- Linear equivalence `(TruncatedTensorAlgebra R M N) ≃ₗ[R] ∀ n : Fin (N + 1), ⨂[R]^n.val M`. -/
def coeffLinearEquiv :
    TruncatedTensorAlgebra R M N ≃ₗ[R] ∀ n : Fin (N + 1), ⨂[R]^n.val M where
  toFun := coeff
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instContinuousAdd [∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)]
    [∀ n : Fin (N + 1), ContinuousAdd (⨂[R]^n.val M)] :
    ContinuousAdd (TruncatedTensorAlgebra R M N) :=
  isInducing_coeff.continuousAdd coeffLinearEquiv.toAddMonoidHom

instance instContinuousSMul [TopologicalSpace R]
    [∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)]
    [∀ n : Fin (N + 1), ContinuousSMul R (⨂[R]^n.val M)] :
    ContinuousSMul R (TruncatedTensorAlgebra R M N) :=
  isInducing_coeff.continuousSMul continuous_id rfl

theorem locallyConvexSpace_of_coeff {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [∀ n : Fin (N + 1), Module 𝕜 (⨂[R]^n.val M)] [Module 𝕜 (TruncatedTensorAlgebra R M N)]
    [∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)]
    [∀ n : Fin (N + 1), LocallyConvexSpace 𝕜 (⨂[R]^n.val M)]
    (hsmul : ∀ (c : 𝕜) (a : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)),
      (c • a).coeff n = c • a.coeff n) :
    LocallyConvexSpace 𝕜 (TruncatedTensorAlgebra R M N) :=
  let f : TruncatedTensorAlgebra R M N →ₗ[𝕜] ∀ n : Fin (N + 1), ⨂[R]^n.val M :=
    { toFun := coeff, map_add' := fun _ _ ↦ rfl, map_smul' := fun c a ↦ funext (hsmul c a) }
  Topology.IsInducing.locallyConvexSpace (f := f) isInducing_coeff

@[continuity, fun_prop]
theorem _root_.ExtendedTensorAlgebra.continuous_truncateAlgHom [∀ n, TopologicalSpace (⨂[R]^n M)]
    (N : ℕ) :
    Continuous (ExtendedTensorAlgebra.truncateAlgHom N :
      ExtendedTensorAlgebra R M →ₐ[R] TruncatedTensorAlgebra R M N) := by
  rw [continuous_iff_continuous_coeff]
  intro n; exact ExtendedTensorAlgebra.continuous_coeff n.val

@[continuity, fun_prop]
theorem continuous_truncateLE {M' N : ℕ} (h : M' ≤ N)
    [tN : ∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)]
    [tM : ∀ m : Fin (M' + 1), TopologicalSpace (⨂[R]^m.val M)]
    (htop : ∀ m : Fin (M' + 1), tM m = tN ⟨m.val, by omega⟩) :
    Continuous (truncateLE h :
      TruncatedTensorAlgebra R M N →ₐ[R] TruncatedTensorAlgebra R M M') := by
  rw [continuous_iff_continuous_coeff]
  intro m
  have hc := continuous_coeff (R := R) (M := M) (N := N) ⟨m.val, by omega⟩
  rwa [htop m]

end GeneralTopology

section RingTopology

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {N : ℕ}

instance instIsTopologicalAddGroup [∀ n : Fin (N + 1), TopologicalSpace (⨂[R]^n.val M)]
    [∀ n : Fin (N + 1), IsTopologicalAddGroup (⨂[R]^n.val M)] :
    IsTopologicalAddGroup (TruncatedTensorAlgebra R M N) :=
  isInducing_coeff.isTopologicalAddGroup coeffLinearEquiv.toAddMonoidHom

end RingTopology

section EuclideanTopology

/-- Locally convex space instance over `ℝ` on
`TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N`. -/
instance instLocallyConvexSpaceEuclidean (d N : ℕ) :
    LocallyConvexSpace ℝ (TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N) :=
  locallyConvexSpace_of_coeff fun _ _ _ ↦ rfl

instance instContinuousMulEuclidean (d N : ℕ) :
    ContinuousMul (TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N) where
  continuous_mul :=
    continuous_iff_continuous_coeff.mpr fun n ↦
      continuous_finsetSum (Finset.univ : Finset (Fin (n.val + 1))) fun k _ ↦
        TensorPower.continuous_castMul (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
          ((continuous_coeff ⟨k.val, by omega⟩).comp continuous_fst)
          ((continuous_coeff ⟨n.val - k.val, by omega⟩).comp continuous_snd)

/-- `TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N` is a topological ring. -/
instance instIsTopologicalRingEuclidean (d N : ℕ) :
    IsTopologicalRing (TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N) where
  continuous_add := continuous_add
  continuous_mul := continuous_mul
  continuous_neg := continuous_neg

/-- Supremum product `MetricSpace` structure on
`TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N` whose uniformity and topology are
definitionally the product uniformity and product topology. -/
noncomputable instance instMetricSpaceEuclidean (d N : ℕ) :
    MetricSpace (TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N) :=
  MetricSpace.induced coeff coeff_injective inferInstance

instance instFiniteDimensionalEuclidean (d N : ℕ) :
    FiniteDimensional ℝ (TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N) :=
  LinearEquiv.finiteDimensional
    ((algEquivTruncatedTensor (EuclideanSpace.stdBasis d) N).toLinearEquiv.trans
      (TruncatedTensor.coeffLinearEquiv ℝ (Fin d) N)).symm

@[continuity, fun_prop]
theorem continuous_truncateLE_euclidean (d : ℕ) {M' N : ℕ} (h : M' ≤ N) :
    Continuous (truncateLE h :
      TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N →ₐ[ℝ]
        TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) M') :=
  continuous_truncateLE h fun _ ↦ rfl

/-- Continuity of `invOfCounitOne` on `TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N`. -/
@[continuity, fun_prop]
theorem continuous_invOfCounitOne (d N : ℕ) :
    Continuous (invOfCounitOne :
      TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N →
        TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N) := by
  have hpad : Continuous (zeroPad :
      TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N →
        ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [ExtendedTensorAlgebra.continuous_iff_continuous_coeff]
    intro m
    by_cases hm : m ≤ N
    · have hfn : (fun a : TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N ↦
          (zeroPad a).coeff m) = fun a ↦ a.coeff ⟨m, Nat.lt_succ_of_le hm⟩ :=
        funext fun a ↦ coeff_zeroPad_of_le a ⟨m, Nat.lt_succ_of_le hm⟩
      rw [hfn]
      exact continuous_coeff ⟨m, Nat.lt_succ_of_le hm⟩
    · have hfn : (fun a : TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N ↦
          (zeroPad a).coeff m) = fun _ ↦ 0 :=
        funext fun a ↦ coeff_zeroPad_of_gt a (Nat.lt_of_not_ge hm)
      rw [hfn]
      exact continuous_const
  exact (ExtendedTensorAlgebra.continuous_truncateAlgHom N).comp
    ((ExtendedTensorAlgebra.continuous_invOfCounitOne d).comp hpad)

/-- Canonical continuous `ℝ`-linear coordinate isomorphism between
`TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N` and the finite-dimensional coordinate
space `TruncatedTensor.WordIndex (Fin d) N → ℝ`. -/
noncomputable def continuousLinearEquivWordIndex (d N : ℕ) :
    TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N ≃L[ℝ]
      (TruncatedTensor.WordIndex (Fin d) N → ℝ) :=
  ((algEquivTruncatedTensor (EuclideanSpace.stdBasis d) N).toLinearEquiv.trans
    (TruncatedTensor.coeffLinearEquiv ℝ (Fin d) N)).toContinuousLinearEquiv

@[simp, grind =] lemma continuousLinearEquivWordIndex_apply (d N : ℕ)
    (a : TruncatedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) N)
    (idx : TruncatedTensor.WordIndex (Fin d) N) :
    continuousLinearEquivWordIndex d N a idx =
      wordCoordLinearMap (EuclideanSpace.stdBasis d) (List.ofFn idx.2) a := rfl

end EuclideanTopology

end TruncatedTensorAlgebra

/-! ### 3. Continuous Linear Dual Characterization and Benchmarks on $T((\mathbb{R}^d))$ -/

namespace ExtendedTensorAlgebra

section ContinuousDual

/-- Continuity of every word-coordinate functional
`wordCoordLinearMap (EuclideanSpace.stdBasis d) w` on
`ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
@[continuity, fun_prop]
theorem continuous_wordCoordLinearMap (d : ℕ) (w : List (Fin d)) :
    Continuous (wordCoordLinearMap (EuclideanSpace.stdBasis d) w) := by
  have hlin :
      (⇑(wordCoordLinearMap (EuclideanSpace.stdBasis d) w)) =
        (TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ (Fin d)) w.length
          (fun r : Fin w.length ↦ (EuclideanSpace.stdBasis d).coord w[r.val])) ∘
          fun a ↦ a.coeff w.length := rfl
  rw [hlin]
  have : FiniteDimensional ℝ (⨂[ℝ]^w.length (EuclideanSpace ℝ (Fin d))) :=
    Module.Finite.of_basis
      (Basis.piTensorProduct fun _ : Fin w.length ↦ EuclideanSpace.stdBasis d)
  exact LinearMap.continuous_of_finiteDimensional _ |>.comp (continuous_coeff w.length)

/-- Continuity of the word-series synthesis map `ofWordFun (EuclideanSpace.stdBasis d)` from the
product space `List (Fin d) → ℝ` into `ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
@[continuity, fun_prop]
theorem continuous_ofWordFun (d : ℕ) :
    Continuous (ofWordFun (EuclideanSpace.stdBasis d) :
      (List (Fin d) → ℝ) →ₗ[ℝ] ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) := by
  rw [continuous_iff_continuous_coeff]
  intro n
  simp only [coeff_ofWordFun]
  exact continuous_finsetSum _ fun u _ ↦
    Continuous.smul (continuous_apply (List.ofFn u))
      (continuous_const : Continuous fun _ : List (Fin d) → ℝ ↦
        PiTensorProduct.tprod ℝ fun r ↦ EuclideanSpace.stdBasis d (u r))

/-- **Continuous Linear Dual Characterization of $T((\mathbb{R}^d))$**: an $\mathbb{R}$-linear
functional $L : T((\mathbb{R}^d)) \to \mathbb{R}$ is continuous for the product topology if and
only if it belongs to the finite-word dual submodule
$T((\mathbb{R}^d)^*) = \mathrm{span}_{\mathbb{R}}\{(\cdot)^w \mid w \in [d]^*\}$. -/
theorem continuous_iff_mem_wordDualSubmodule (d : ℕ)
    (L : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))) :
    Continuous L ↔ L ∈ wordDualSubmodule (EuclideanSpace.stdBasis d) := by
  classical
  let b := EuclideanSpace.stdBasis d
  constructor
  · intro hL
    let F : (List (Fin d) → ℝ) →ₗ[ℝ] ℝ := L.comp (ofWordFun b)
    have hF : Continuous F := hL.comp (continuous_ofWordFun d)
    have hnhds : F ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : List (Fin d) → ℝ) :=
      (Metric.isOpen_ball.preimage hF).mem_nhds (by simp)
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    rcases hnhds with ⟨S, U, hU, hSU⟩
    have hker : ∀ f : List (Fin d) → ℝ, (∀ w ∈ S, f w = 0) → F f = 0 := by
      intro f hf
      by_contra hne
      have habs : 0 < |F f| := abs_pos.mpr hne
      let t : ℝ := (|F f|)⁻¹
      have hmem : t • f ∈ Set.pi (↑S) U := by
        intro w hw
        have hw0 : (t • f) w = 0 := by simp [Pi.smul_apply, hf w hw]
        rw [hw0]
        exact mem_of_mem_nhds (hU w)
      have hlt : |F (t • f)| < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hSU hmem
      have h1 : |F (t • f)| = 1 := by
        rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ habs.ne']
      linarith
    have hL_eq : L = ∑ w ∈ S, F (Pi.single w 1) • wordCoordLinearMap b w := by
      ext a
      let fa : List (Fin d) → ℝ := fun w ↦ wordCoordLinearMap b w a
      let fS : List (Fin d) → ℝ := ∑ w ∈ S, fa w • Pi.single w (1 : ℝ)
      have hdiff : F (fa - fS) = 0 := by
        refine hker (fa - fS) fun w hw ↦ ?_
        simp only [fS, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hw, ↓reduceIte, sub_self]
      have hFa : F fa = F fS := sub_eq_zero.mp (by rwa [← map_sub])
      have ha_eq : L a = F fa := by
        change L a = L (ofWordFun b fa)
        rw [ofWordFun_wordCoordLinearMap]
      rw [ha_eq, hFa]
      simp only [fS, map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
        fa, mul_comm]
    rw [hL_eq]
    exact Submodule.sum_mem _ fun w _ ↦
      Submodule.smul_mem _ _ (wordCoordLinearMap_mem_wordDualSubmodule b w)
  · intro hL
    induction hL using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨w, rfl⟩
      exact continuous_wordCoordLinearMap d w
    | zero => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul r x _ hx => exact hx.const_smul r

end ContinuousDual

section Benchmarks

/-- Embedding of a vector `v : M` into degree `1` of `ExtendedTensorAlgebra R M`. -/
noncomputable def ofVector {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (v : M) : ExtendedTensorAlgebra R M where
  coeff n := match n with
    | 1 => (TauCeti.TensorPower.oneEquiv R M).symm v
    | _ => 0

@[simp, grind =] lemma coeff_ofVector_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (v : M) : (ofVector (R := R) v).coeff 0 = 0 := rfl

@[simp, grind =] lemma coeff_ofVector_one {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (v : M) :
    (ofVector (R := R) v).coeff 1 = (TauCeti.TensorPower.oneEquiv R M).symm v := rfl

@[grind =] lemma counitAlgHom_ofVector {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (v : M) : (ofVector (R := R) v).counitAlgHom = 0 := by
  simp [counitAlgHom_apply]

@[grind =] lemma levelOneLinearMap_ofVector {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (v : M) :
    (ofVector (R := R) v).levelOneLinearMap = v := by
  simp [levelOneLinearMap_apply]

/-- Concrete non-commutativity benchmark: `ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin 2))`
is non-commutative, witnessed by the degree-`1` basis generators `e₀` and `e₁`. -/
theorem not_comm_euclidean_two :
    ∃ a c : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin 2)), a * c ≠ c * a := by
  let b := EuclideanSpace.stdBasis 2
  let e₀ : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin 2)) := ofVector (b 0)
  let e₁ : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin 2)) := ofVector (b 1)
  refine ⟨e₀, e₁, fun h ↦ ?_⟩
  have hw := congrArg (wordCoordLinearMap b [0, 1]) h
  have h00 : wordCoordLinearMap b [0] e₀ = 1 := by
    simp [e₀, Module.Basis.coord_apply]
  have h11 : wordCoordLinearMap b [1] e₁ = 1 := by
    simp [e₁, Module.Basis.coord_apply]
  have h10 : wordCoordLinearMap b [0] e₁ = 0 := by
    rw [wordCoordLinearMap_singleton, levelOneLinearMap_ofVector, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]
  have hnil₀ : wordCoordLinearMap b [] e₀ = 0 := by simp [e₀]
  have hnil₁ : wordCoordLinearMap b [] e₁ = 0 := by simp [e₁]
  rw [wordCoordLinearMap_mul, wordCoordLinearMap_mul] at hw
  simp only [List.wordConv_cons, List.wordConv_nil, hnil₀, hnil₁, zero_mul, mul_zero, zero_add,
    add_zero, h00, h11, h10] at hw
  norm_num at hw

/-- Non-unit criterion at vanishing counit: over any nontrivial commutative ring `R`, no element
`a : ExtendedTensorAlgebra R M` with `a.counitAlgHom = 0` is a unit. -/
theorem not_isUnit_of_counitAlgHom_eq_zero {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] {a : ExtendedTensorAlgebra R M}
    (ha : a.counitAlgHom = 0) : ¬ IsUnit a := by
  rw [isUnit_iff_isUnit_counit, ha]
  exact not_isUnit_zero

end Benchmarks

end ExtendedTensorAlgebra

namespace TruncatedTensorAlgebra

/-- Non-unit criterion at vanishing counit for `TruncatedTensorAlgebra R M N`. -/
theorem not_isUnit_of_counitAlgHom_eq_zero {R M : Type*}
    [CommRing R] [Nontrivial R] [AddCommMonoid M] [Module R M] {N : ℕ}
    {a : TruncatedTensorAlgebra R M N} (ha : a.counitAlgHom = 0) : ¬ IsUnit a := by
  rw [TruncatedTensorAlgebra.isUnit_iff_isUnit_counit, ha]
  exact not_isUnit_zero

end TruncatedTensorAlgebra
