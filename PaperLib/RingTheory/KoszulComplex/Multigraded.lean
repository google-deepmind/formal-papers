module

public import PaperLib.RingTheory.KoszulComplex.Depth
public import PaperLib.RingTheory.StanleyDepth.SquarefreePoset

/-!
# Multigraded Koszul Complex and Depth Lower Bound for Squarefree Ideal Factors

For a commutative ring `K`, a natural number `n`, the polynomial ring
`S = MvPolynomial (Fin n) K`, and a `ℤⁿ`-graded `S`-module `(N, ℳ)`, each chain module
`⋀[S]^p (Fin n → S) ⊗[S] N` of the coordinate Koszul complex
`PaperLib.koszulModuleComplex (Fintype.linearCombination S MvPolynomial.X) N` carries a canonical
`ℤⁿ`-multigrading `MvPolynomial.koszulModulePiece ℳ p`: an element `z` has multidegree
`a : Fin n →₀ ℤ` iff each exterior-basis coordinate `koszulCoeffProj K n N p s z` lies in
`ℳ (a - finsetExpInt s.val)`.

The Koszul differential preserves each homogeneous piece, splitting `koszulModuleComplex` into
the `K`-linear chain complexes `MvPolynomial.koszulMultigradedComplex ℳ a` and identifying
positive-degree exactness of `koszulModuleComplex` with exactness of
`koszulMultigradedComplex ℳ a` for all `a : Fin n →₀ ℤ`. For squarefree monomial ideals
`I, J ⊆ S` and `N = idealFactor I J`, an explicit `K`-linear contracting homotopy using
`MvPolynomial.idealFactorDivX` kills all homology in multidegrees `a` with `∃ j₀, 2 ≤ a j₀`,
while multidegrees with a negative coordinate or with `0 ≤ a j ≤ 1` vanish in degrees `p > n - d`
when `IsGeneratedInDegreeGe I d`. Combining this with
`MvPolynomial.le_mvPolyGradedDepth_iff_subsingleton_koszulHomology` yields the unconditional
depth lower bound `(d : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J)`.

## Main declarations

* `MvPolynomial.finsetExpInt`: `ℤ`-valued indicator exponent vector of a `Finset σ`.
* `MvPolynomial.koszulCoeffProj`, `MvPolynomial.koszulCoeffEquiv`: exterior-basis coordinate
  projections and `S`-linear equivalence `⋀[S]^p (Fin n → S) ⊗[S] N ≃ₗ[S] powersetCard → N`.
* `MvPolynomial.koszulModulePiece`, `MvPolynomial.koszulModulePiece_isInternal`,
  `MvPolynomial.koszulModulePieceDecomposition`: `ℤⁿ`-multigrading on `⋀[S]^p (Fin n → S) ⊗[S] N`
  and its internal direct-sum decomposition.
* `MvPolynomial.koszulModuleDifferential_mem_koszulModulePiece`,
  `MvPolynomial.koszulMultigradedDifferential`, `MvPolynomial.koszulMultigradedComplex`,
  `MvPolynomial.exactAt_koszulModuleComplex_iff_forall_exactAt_koszulMultigradedComplex`,
  `MvPolynomial.nontrivial_koszulHomology_succ_of_not_exactAt`: homogeneous Koszul subcomplexes
  `K(X; N)_a` and multigraded exactness / homology-nonvanishing criteria.
* `MvPolynomial.idealFactorDivX`,
  `MvPolynomial.subsingleton_koszulModulePiece_idealFactor_of_neg`,
  `MvPolynomial.exactAt_koszulMultigradedComplex_idealFactor_of_two_le`,
  `MvPolynomial.subsingleton_koszulModulePiece_idealFactor_of_squarefree_of_lt`,
  `MvPolynomial.le_mvPolyGradedDepth_idealFactor`: contracting homotopy for squarefree monomial
  ideal factors `I / (I ∩ J)` and the degree depth lower bound `(d : ℕ∞) ≤ depth(I / (I ∩ J))`.
* `MvPolynomial.mvPolyGradedDepth_fin_two_idealFactor_eq_one`,
  `MvPolynomial.mvPolyGradedDepth_pathIdealFactor_fin_three`,
  `MvPolynomial.satisfiesStanleyConjecture_pathIdealFactor_fin_three`: concrete `Fin 2` and
  `Fin 3` witnesses over `ℚ`.

## References

* Dorin Popescu, *Upper bounds of depth of monomial ideals*, arXiv:1206.3977 (2012) (source
  licensed under CC-PDDC).
-/

public section

universe u w

open DirectSum CategoryTheory TauCeti PaperLib
open scoped TensorProduct

namespace MvPolynomial

/-! ### 1. Integer Indicator Exponent Vectors -/

section FinsetExpInt

variable {σ : Type*}

/-- Integer-valued indicator exponent vector `natToIntMultigrade (finsetExp A) : σ →₀ ℤ` of a
finite subset `A : Finset σ`. -/
noncomputable def finsetExpInt (A : Finset σ) : σ →₀ ℤ :=
  natToIntMultigrade (finsetExp A)

/-- Definitional unfolding of `MvPolynomial.finsetExpInt`. -/
lemma finsetExpInt_def (A : Finset σ) :
    finsetExpInt A = natToIntMultigrade (finsetExp A) := by rfl

/-- Coordinatewise evaluation of `MvPolynomial.finsetExpInt A`. -/
@[simp, grind =]
theorem finsetExpInt_apply [DecidableEq σ] (A : Finset σ) (k : σ) :
    finsetExpInt A k = if k ∈ A then (1 : ℤ) else 0 := by
  rw [finsetExpInt_def, natToIntMultigrade_apply, finsetExp_apply]; split_ifs <;> rfl

/-- `finsetExpInt` sends the empty set to `0`. -/
@[simp, grind =]
theorem finsetExpInt_empty : finsetExpInt (∅ : Finset σ) = 0 := by classical ext k; simp

/-- `finsetExpInt` sends a singleton `{i}` to `Finsupp.single i 1`. -/
@[simp, grind =]
theorem finsetExpInt_singleton (i : σ) :
    finsetExpInt ({i} : Finset σ) = Finsupp.single i (1 : ℤ) := by
  classical ext k; simp [Finsupp.single_apply, eq_comm]

/-- Every coordinate of `finsetExpInt A` is nonnegative. -/
@[simp]
theorem finsetExpInt_nonneg (A : Finset σ) (k : σ) : 0 ≤ finsetExpInt A k := by
  classical rw [finsetExpInt_apply]; split_ifs <;> decide

/-- Set difference formula for `finsetExpInt` when `B ⊆ A`. -/
theorem finsetExpInt_sdiff [DecidableEq σ] {A B : Finset σ} (hBA : B ⊆ A) :
    finsetExpInt (A \ B) = finsetExpInt A - finsetExpInt B := by
  ext k; simp only [FunLike.coe_sub, Pi.sub_apply, finsetExpInt_apply, Finset.mem_sdiff]
  by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B
  · simp only [hkA, hkB, not_true_eq_false, and_false, ↓reduceIte, sub_self]
  · simp only [hkA, hkB, not_false_eq_true, and_self, ↓reduceIte, sub_zero]
  · exact absurd (hBA hkB) hkA
  · simp only [hkA, hkB, false_and, ↓reduceIte, sub_self]

/-- Splitting off a member `i ∈ A` expresses `finsetExpInt A` as
`finsetExpInt (A.erase i) + Finsupp.single i 1`. -/
theorem finsetExpInt_erase_add_single [DecidableEq σ] {A : Finset σ} {i : σ} (hi : i ∈ A) :
    finsetExpInt (A.erase i) + Finsupp.single i (1 : ℤ) = finsetExpInt A := by
  ext k; simp only [FunLike.coe_add, Pi.add_apply, finsetExpInt_apply, Finsupp.single_apply,
    Finset.mem_erase]
  by_cases hki : k = i
  · subst hki; simp [hi]
  · simp [hki]

/-- Inserting an element `i ∉ A` adds `Finsupp.single i 1` to `finsetExpInt A`. -/
theorem finsetExpInt_insert_of_notMem [DecidableEq σ] {A : Finset σ} {i : σ} (hi : i ∉ A) :
    finsetExpInt (insert i A) = finsetExpInt A + Finsupp.single i (1 : ℤ) := by
  have h := finsetExpInt_erase_add_single (Finset.mem_insert_self i A)
  rw [Finset.erase_insert hi] at h; exact h.symm

end FinsetExpInt

/-! ### 2. Multigraded Decomposition of the Koszul Complex with Coefficients -/

section MultigradedKoszul

variable {K : Type u} [CommRing K] {n : ℕ}

section CoeffProj

variable (K n)
variable (N : Type w) [AddCommGroup N] [Module (MvPolynomial (Fin n) K) N]

/-- Projection from `⋀[S]^p (Fin n → S) ⊗[S] N` onto `N` extracting the coefficient at the
exterior-power basis element indexed by `s : Set.powersetCard (Fin n) p`. -/
noncomputable def koszulCoeffProj (p : ℕ) (s : Set.powersetCard (Fin n) p) :
    (⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K) ⊗[MvPolynomial (Fin n) K] N)
      →ₗ[MvPolynomial (Fin n) K] N :=
  (TensorProduct.lid (MvPolynomial (Fin n) K) N).toLinearMap ∘ₗ
    LinearMap.rTensor N
      (((Pi.basisFun (MvPolynomial (Fin n) K) (Fin n)).exteriorPower p).coord s)

/-- Definitional unfolding of `MvPolynomial.koszulCoeffProj`. -/
lemma koszulCoeffProj_def (p : ℕ) (s : Set.powersetCard (Fin n) p) :
    koszulCoeffProj K n N p s =
      (TensorProduct.lid (MvPolynomial (Fin n) K) N).toLinearMap ∘ₗ
        LinearMap.rTensor N
          (((Pi.basisFun (MvPolynomial (Fin n) K) (Fin n)).exteriorPower p).coord s) := by rfl

/-- Evaluation of `koszulCoeffProj` on a pure tensor `x ⊗ₜ[S] y`. -/
@[simp, grind =]
theorem koszulCoeffProj_tmul (p : ℕ) (s : Set.powersetCard (Fin n) p)
    (x : ⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K)) (y : N) :
    koszulCoeffProj K n N p s (x ⊗ₜ[MvPolynomial (Fin n) K] y) =
      ((Pi.basisFun (MvPolynomial (Fin n) K) (Fin n)).exteriorPower p).repr x s • y := by
  simp [koszulCoeffProj_def]

/-- Evaluation of `koszulCoeffProj` on a basis pure tensor `b.exteriorPower p t ⊗ₜ[S] y`. -/
theorem koszulCoeffProj_basis_tmul (p : ℕ) (s t : Set.powersetCard (Fin n) p) (y : N) :
    koszulCoeffProj K n N p s
        (((Pi.basisFun (MvPolynomial (Fin n) K) (Fin n)).exteriorPower p t)
          ⊗ₜ[MvPolynomial (Fin n) K] y) =
      if t = s then y else 0 := by
  rw [koszulCoeffProj_tmul, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : t = s
  · subst h; simp
  · simp [h, Ne.symm h]

end CoeffProj

private lemma koszulCoeffProj_congr {N : Type w} [AddCommGroup N]
    [Module (MvPolynomial (Fin n) K) N] {p : ℕ} {s₁ s₂ : Set.powersetCard (Fin n) p}
    (h : s₁.val = s₂.val)
    (z : ⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K)
      ⊗[MvPolynomial (Fin n) K] N) :
    koszulCoeffProj K n N p s₁ z = koszulCoeffProj K n N p s₂ z :=
  congrArg (fun s ↦ koszulCoeffProj K n N p s z) (Subtype.ext h)

section CoeffProj

variable (K n)
variable (N : Type w) [AddCommGroup N] [Module (MvPolynomial (Fin n) K) N]

/-- `S`-linear equivalence identifying `⋀[S]^p (Fin n → S) ⊗[S] N` with
`Set.powersetCard (Fin n) p → N` via `koszulCoeffProj`. -/
noncomputable def koszulCoeffEquiv (p : ℕ) :
    (⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K) ⊗[MvPolynomial (Fin n) K] N)
      ≃ₗ[MvPolynomial (Fin n) K] (Set.powersetCard (Fin n) p → N) where
  toFun z s := koszulCoeffProj K n N p s z
  map_add' z₁ z₂ := by ext s; simp
  map_smul' r z := by ext s; simp
  invFun f := ∑ s : Set.powersetCard (Fin n) p,
    ((Pi.basisFun (MvPolynomial (Fin n) K) (Fin n)).exteriorPower p s) ⊗ₜ[MvPolynomial (Fin n) K]
      f s
  left_inv z := by
    let b := (Pi.basisFun (MvPolynomial (Fin n) K) (Fin n)).exteriorPower p
    refine TensorProduct.inductionOn z (fun x y ↦ ?_) fun z₁ z₂ h₁ h₂ ↦ ?_
    · dsimp only; simp only [koszulCoeffProj_tmul]
      trans (∑ s : Set.powersetCard (Fin n) p, b.repr x s • b s) ⊗ₜ[MvPolynomial (Fin n) K] y
      · rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun s _ ↦ (TensorProduct.smul_tmul (b.repr x s) (b s) y).symm
      · rw [b.sum_repr x]
    · dsimp only; simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) h₁ h₂
  right_inv f := by
    ext t
    change koszulCoeffProj K n N p t (∑ s, _ ⊗ₜ[MvPolynomial (Fin n) K] f s) = f t
    simp only [map_sum, koszulCoeffProj_basis_tmul]; simp

/-- Definitional unfolding of `MvPolynomial.koszulCoeffEquiv`. -/
lemma koszulCoeffEquiv_def (p : ℕ) :
    (koszulCoeffEquiv K n N p :
        (⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K) ⊗[MvPolynomial (Fin n) K] N)
          → (Set.powersetCard (Fin n) p → N)) =
      fun z s ↦ koszulCoeffProj K n N p s z := by rfl

/-- Forward evaluation of `MvPolynomial.koszulCoeffEquiv`. -/
@[simp, grind =]
theorem koszulCoeffEquiv_apply (p : ℕ)
    (z : ⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K) ⊗[MvPolynomial (Fin n) K] N)
    (s : Set.powersetCard (Fin n) p) :
    koszulCoeffEquiv K n N p z s = koszulCoeffProj K n N p s z := by rfl

/-- Inverse evaluation of `MvPolynomial.koszulCoeffEquiv`. -/
@[simp, grind =]
theorem koszulCoeffEquiv_symm_apply (p : ℕ) (f : Set.powersetCard (Fin n) p → N) :
    (koszulCoeffEquiv K n N p).symm f =
      ∑ s : Set.powersetCard (Fin n) p,
        ((Pi.basisFun (MvPolynomial (Fin n) K) (Fin n)).exteriorPower p s)
          ⊗ₜ[MvPolynomial (Fin n) K] f s := by rfl

/-- Coordinatewise expansion of `koszulModuleDifferential (Fintype.linearCombination S X) N p`
under `koszulCoeffProj`. -/
theorem koszulCoeffProj_koszulModuleDifferential (p : ℕ) (t : Set.powersetCard (Fin n) p)
    (z : ⋀[MvPolynomial (Fin n) K]^(p + 1) (Fin n → MvPolynomial (Fin n) K)
      ⊗[MvPolynomial (Fin n) K] N) :
    koszulCoeffProj K n N p t
        (koszulModuleDifferential
          (Fintype.linearCombination (MvPolynomial (Fin n) K)
            (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N p z) =
      ∑ i : Fin n, if hi : i ∈ t.val then (0 : N) else
        (ExteriorAlgebra.basisEraseSign i (insert i t.val) : ℤ) •
          ((MvPolynomial.X i : MvPolynomial (Fin n) K) •
            koszulCoeffProj K n N (p + 1)
              (Set.powersetCard.ofCard (s := insert i t.val)
                (by rw [Finset.card_insert_of_notMem hi, t.prop])) z) := by
  let S := MvPolynomial (Fin n) K; let b := Pi.basisFun S (Fin n)
  let φ : Module.Dual S (Fin n → S) := Fintype.linearCombination S (MvPolynomial.X : Fin n → S)
  refine TensorProduct.inductionOn z (fun x y ↦ ?_) fun z₁ z₂ h₁ h₂ ↦ ?_
  · rw [koszulModuleDifferential_tmul, koszulCoeffProj_tmul, b.koszulDifferential_eq_sum φ p x,
      map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hφ : φ (b i) = MvPolynomial.X i := by simp [φ, b]
    rw [map_smul, _root_.smul_apply, hφ, smul_eq_mul, mul_smul]
    by_cases hi : i ∈ t.val
    · simp only [hi, ↓reduceDIte]
      suffices hzero : (b.exteriorPower p).repr (koszulDifferential (b.coord i) p x) t = 0 by
        rw [hzero, zero_smul, smul_zero]
      rw [← (b.exteriorPower (p + 1)).sum_repr x, map_sum, map_sum,
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [map_smul, map_smul, _root_.smul_apply]
      by_cases hiu : i ∈ u.val
      · rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem hiu, map_zsmul_unit,
          Module.Basis.repr_self, _root_.smul_apply, Finsupp.single_apply]
        have hne : t ≠ Set.powersetCard.eraseOfMem u hiu := by
          intro heq; have hmem : i ∈ t.val := hi; rw [heq] at hmem; simp at hmem
        simp [hne]
      · rw [b.koszulDifferential_coord_exteriorPower_basis_of_notMem hiu, map_zero,
          _root_.zero_apply, smul_zero]
    · simp only [hi, ↓reduceDIte]
      let s : Set.powersetCard (Fin n) (p + 1) :=
        Set.powersetCard.ofCard (s := insert i t.val)
          (by rw [Finset.card_insert_of_notMem hi, t.prop])
      have his : i ∈ s.val := Finset.mem_insert_self i t.val
      have her : Set.powersetCard.eraseOfMem s his = t := by
        ext k; simp [s, Finset.erase_insert hi]
      have hrepr := b.exteriorPower_basis_repr_koszulDifferential_coord x (i := i) (s := s) his
      rw [her] at hrepr
      rw [hrepr, koszulCoeffProj_tmul, Units.smul_def, smul_assoc,
        smul_comm (MvPolynomial.X i : S) (ExteriorAlgebra.basisEraseSign i s.val : ℤ)]
      dsimp only [s, b, S]; rfl
  · simp only [map_add, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [rw [add_zero]; rw [smul_add, smul_add]]

end CoeffProj

section PieceAndComplex

variable {N : Type w} [AddCommGroup N] [Module K N] [Module (MvPolynomial (Fin n) K) N]
  [IsScalarTower K (MvPolynomial (Fin n) K) N]

/-- Homogeneous piece of multidegree `a : Fin n →₀ ℤ` in `⋀[S]^p (Fin n → S) ⊗[S] N`, consisting
of elements whose exterior-basis coordinate at `s` lies in `ℳ (a - finsetExpInt s.val)`. -/
noncomputable def koszulModulePiece (ℳ : (Fin n →₀ ℤ) → Submodule K N) (p : ℕ)
    (a : Fin n →₀ ℤ) :
    Submodule K
      (⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K)
        ⊗[MvPolynomial (Fin n) K] N) :=
  ⨅ s : Set.powersetCard (Fin n) p,
    Submodule.comap ((koszulCoeffProj K n N p s).restrictScalars K)
      (ℳ (a - finsetExpInt s.val))

/-- Definitional unfolding of `MvPolynomial.koszulModulePiece`. -/
lemma koszulModulePiece_def (ℳ : (Fin n →₀ ℤ) → Submodule K N) (p : ℕ) (a : Fin n →₀ ℤ) :
    koszulModulePiece ℳ p a =
      ⨅ s : Set.powersetCard (Fin n) p,
        Submodule.comap ((koszulCoeffProj K n N p s).restrictScalars K)
          (ℳ (a - finsetExpInt s.val)) := by rfl

/-- Membership characterization for `MvPolynomial.koszulModulePiece`. -/
@[simp, grind =]
theorem mem_koszulModulePiece_iff {ℳ : (Fin n →₀ ℤ) → Submodule K N} {p : ℕ} {a : Fin n →₀ ℤ}
    {z : ⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K)
      ⊗[MvPolynomial (Fin n) K] N} :
    z ∈ koszulModulePiece ℳ p a ↔
      ∀ s : Set.powersetCard (Fin n) p,
        koszulCoeffProj K n N p s z ∈ ℳ (a - finsetExpInt s.val) := by
  simp [koszulModulePiece_def]

omit [Module (MvPolynomial (Fin n) K) N] [IsScalarTower K (MvPolynomial (Fin n) K) N] in
private lemma isInternal_pi_shift (ℳ : (Fin n →₀ ℤ) → Submodule K N) [DirectSum.Decomposition ℳ]
    (p : ℕ) :
    DirectSum.IsInternal (fun a : Fin n →₀ ℤ ↦
      Submodule.pi Set.univ (fun s : Set.powersetCard (Fin n) p ↦
        ℳ (a - finsetExpInt s.val))) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro t v hv hv0 a ha; ext s
    have hind : iSupIndep (fun b : Fin n →₀ ℤ ↦ ℳ (b - finsetExpInt s.val)) :=
      (DirectSum.IsInternal.comp_equiv (DirectSum.Decomposition.isInternal ℳ)
        (Equiv.subRight (finsetExpInt s.val))).submodule_iSupIndep
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind t (fun b ↦ v b s)
      (fun b hb ↦ hv b hb s (Set.mem_univ s)) (by simpa using congrFun hv0 s) a ha
  · rw [eq_top_iff]; intro f _
    have hsum : f = ∑ s : Set.powersetCard (Fin n) p,
        (Pi.single s (f s) : Set.powersetCard (Fin n) p → N) := by
      ext t; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    have hsingle : (Pi.single s (f s) : Set.powersetCard (Fin n) p → N) =
        ∑ b ∈ (DirectSum.decompose ℳ (f s)).support,
          (Pi.single s (DirectSum.decompose ℳ (f s) b : N) :
            Set.powersetCard (Fin n) p → N) := by
      ext t; simp only [Finset.sum_apply, Pi.single_apply]
      split_ifs <;> [exact (DirectSum.sum_support_decompose ℳ (f s)).symm; simp]
    rw [hsingle]
    refine Submodule.sum_mem _ fun b _ ↦
      Submodule.mem_iSup_of_mem (b + finsetExpInt s.val) fun t _ ↦ ?_
    by_cases hts : t = s
    · subst hts; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hts]

/-- The multigraded pieces `koszulModulePiece ℳ p a` give an internal direct-sum decomposition of
`⋀[S]^p (Fin n → S) ⊗[S] N`. -/
theorem koszulModulePiece_isInternal (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [DirectSum.Decomposition ℳ] (p : ℕ) :
    DirectSum.IsInternal (koszulModulePiece ℳ p) := by
  let e : (Set.powersetCard (Fin n) p → N) ≃ₗ[K]
      (⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K)
        ⊗[MvPolynomial (Fin n) K] N) :=
    ((koszulCoeffEquiv K n N p).restrictScalars K).symm
  have hmap : (fun a : Fin n →₀ ℤ ↦
      (Submodule.pi Set.univ (fun s : Set.powersetCard (Fin n) p ↦
        ℳ (a - finsetExpInt s.val))).map e.toLinearMap) = koszulModulePiece ℳ p := by
    funext a; ext z
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_const,
      LinearEquiv.coe_toLinearMap, mem_koszulModulePiece_iff]
    refine ⟨?_, fun hz ↦ ⟨(koszulCoeffEquiv K n N p) z, hz,
      (koszulCoeffEquiv K n N p).symm_apply_apply z⟩⟩
    rintro ⟨f, hf, rfl⟩ s
    have heq : koszulCoeffProj K n N p s (e f) = f s := by
      dsimp only [e]; rw [← koszulCoeffEquiv_apply]
      exact congrFun ((koszulCoeffEquiv K n N p).apply_symm_apply f) s
    exact heq ▸ hf s
  simpa only [hmap] using DirectSum.IsInternal.map_linearEquiv (isInternal_pi_shift ℳ p) e

/-- Bundled `DirectSum.Decomposition` instance on `koszulModulePiece ℳ p`. -/
@[instance_reducible]
noncomputable def koszulModulePieceDecomposition (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [DirectSum.Decomposition ℳ] (p : ℕ) :
    DirectSum.Decomposition (koszulModulePiece ℳ p) :=
  (koszulModulePiece_isInternal ℳ p).chooseDecomposition

/-- The coordinate Koszul differential `d_p^{X, N}` maps `koszulModulePiece ℳ (p + 1) a` into
`koszulModulePiece ℳ p a`. -/
theorem koszulModuleDifferential_mem_koszulModulePiece (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] {p : ℕ} {a : Fin n →₀ ℤ}
    {z : ⋀[MvPolynomial (Fin n) K]^(p + 1) (Fin n → MvPolynomial (Fin n) K)
      ⊗[MvPolynomial (Fin n) K] N}
    (hz : z ∈ koszulModulePiece ℳ (p + 1) a) :
    koszulModuleDifferential
        (Fintype.linearCombination (MvPolynomial (Fin n) K)
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N p z ∈
      koszulModulePiece ℳ p a := by
  rw [mem_koszulModulePiece_iff] at hz ⊢; intro t; rw [koszulCoeffProj_koszulModuleDifferential]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : i ∈ t.val
  · simp only [hi, ↓reduceDIte]; exact Submodule.zero_mem _
  · simp only [hi, ↓reduceDIte]
    let s : Set.powersetCard (Fin n) (p + 1) :=
      Set.powersetCard.ofCard (s := insert i t.val)
        (by rw [Finset.card_insert_of_notMem hi, t.prop])
    have hsmul : (MvPolynomial.X i : MvPolynomial (Fin n) K) • koszulCoeffProj K n N (p + 1) s z ∈
        ℳ (Finsupp.single i (1 : ℤ) + (a - finsetExpInt s.val)) :=
      SetLike.GradedSMul.smul_mem (X_mem_multigradedPiece i) (hz s)
    have hdeg : Finsupp.single i (1 : ℤ) + (a - finsetExpInt s.val) = a - finsetExpInt t.val := by
      dsimp only [s]; rw [Set.powersetCard.val_ofCard, finsetExpInt_insert_of_notMem hi]; abel
    exact zsmul_mem (hdeg ▸ hsmul) _

/-- Restricted `K`-linear differential on the `a`-multigraded summand of `K(X; N)`. -/
noncomputable def koszulMultigradedDifferential (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) (p : ℕ) :
    koszulModulePiece ℳ (p + 1) a →ₗ[K] koszulModulePiece ℳ p a where
  toFun z := ⟨koszulModuleDifferential
    (Fintype.linearCombination (MvPolynomial (Fin n) K)
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N p z.val,
    koszulModuleDifferential_mem_koszulModulePiece ℳ z.property⟩
  map_add' z₁ z₂ := by ext; simp
  map_smul' c z := by ext; simp [LinearMap.map_smul_of_tower]

/-- Definitional unfolding of `MvPolynomial.koszulMultigradedDifferential`. -/
lemma koszulMultigradedDifferential_def (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) (p : ℕ) :
    (koszulMultigradedDifferential ℳ a p :
        koszulModulePiece ℳ (p + 1) a → koszulModulePiece ℳ p a) =
      fun z ↦ ⟨koszulModuleDifferential
        (Fintype.linearCombination (MvPolynomial (Fin n) K)
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N p z.val,
        koszulModuleDifferential_mem_koszulModulePiece ℳ z.property⟩ := by rfl

/-- Evaluation of `koszulMultigradedDifferential` on underlying elements. -/
@[simp, grind =]
theorem koszulMultigradedDifferential_apply (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) (p : ℕ)
    (z : koszulModulePiece ℳ (p + 1) a) :
    (koszulMultigradedDifferential ℳ a p z :
        ⋀[MvPolynomial (Fin n) K]^p (Fin n → MvPolynomial (Fin n) K)
          ⊗[MvPolynomial (Fin n) K] N) =
      koszulModuleDifferential
        (Fintype.linearCombination (MvPolynomial (Fin n) K)
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N p z.val := by rfl

/-- Consecutive multigraded Koszul differentials compose to zero. -/
@[simp]
theorem koszulMultigradedDifferential_comp_koszulMultigradedDifferential
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ]
    (a : Fin n →₀ ℤ) (p : ℕ) :
    koszulMultigradedDifferential ℳ a p ∘ₗ koszulMultigradedDifferential ℳ a (p + 1) = 0 := by
  ext z; simp

/-- Elementwise square-zero identity for `koszulMultigradedDifferential`. -/
@[simp]
theorem koszulMultigradedDifferential_koszulMultigradedDifferential
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ]
    (a : Fin n →₀ ℤ) (p : ℕ) (z : koszulModulePiece ℳ (p + 2) a) :
    koszulMultigradedDifferential ℳ a p (koszulMultigradedDifferential ℳ a (p + 1) z) = 0 := by
  ext; simp

/-- The multidegree-`a` `K`-linear subcomplex `K(X; N)_a` of `koszulModuleComplex (X) N`. -/
@[expose] noncomputable def koszulMultigradedComplex (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) :
    ChainComplex (ModuleCat.{max u w} K) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of K (koszulModulePiece ℳ p a))
    (fun p ↦ ModuleCat.ofHom (koszulMultigradedDifferential ℳ a p))
    fun p ↦ ModuleCat.hom_ext
      (koszulMultigradedDifferential_comp_koszulMultigradedDifferential ℳ a p)

/-- Definitional unfolding of `MvPolynomial.koszulMultigradedComplex`. -/
lemma koszulMultigradedComplex_def (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) :
    koszulMultigradedComplex ℳ a =
      ChainComplex.of (fun p ↦ ModuleCat.of K (koszulModulePiece ℳ p a))
        (fun p ↦ ModuleCat.ofHom (koszulMultigradedDifferential ℳ a p))
        fun p ↦ ModuleCat.hom_ext
          (koszulMultigradedDifferential_comp_koszulMultigradedDifferential ℳ a p) := by rfl

/-- In degree `p`, the chain module of `koszulMultigradedComplex ℳ a` is
`ModuleCat.of K (koszulModulePiece ℳ p a)`. -/
@[simp, grind =]
theorem koszulMultigradedComplex_X (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) (p : ℕ) :
    (koszulMultigradedComplex ℳ a).X p = ModuleCat.of K (koszulModulePiece ℳ p a) := by rfl

/-- The differential `(p + 1) → p` of `koszulMultigradedComplex ℳ a` is
`koszulMultigradedDifferential ℳ a p`. -/
theorem koszulMultigradedComplex_d (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) (p : ℕ) :
    (koszulMultigradedComplex ℳ a).d (p + 1) p =
      ModuleCat.ofHom (koszulMultigradedDifferential ℳ a p) := by
  simp [koszulMultigradedComplex]

/-- Elementwise evaluation of the differential of `koszulMultigradedComplex ℳ a`. -/
@[simp, grind =]
theorem koszulMultigradedComplex_d_apply (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) (p : ℕ)
    (z : koszulModulePiece ℳ (p + 1) a) :
    ((koszulMultigradedComplex ℳ a).d (p + 1) p).hom z =
      koszulMultigradedDifferential ℳ a p z :=
  congr($(koszulMultigradedComplex_d ℳ a p).hom z)

namespace koszulMultigradedComplex

/-- The multidegree-`a` Koszul subcomplex is exact at `k + 1` iff
`koszulMultigradedDifferential ℳ a (k + 1)` and `koszulMultigradedDifferential ℳ a k` are exact.
-/
theorem exactAt_succ_iff (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (a : Fin n →₀ ℤ) (k : ℕ) :
    (koszulMultigradedComplex ℳ a).ExactAt (k + 1) ↔
      Function.Exact (koszulMultigradedDifferential ℳ a (k + 1))
        (koszulMultigradedDifferential ℳ a k) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, koszulMultigradedComplex_d]
  rfl

end koszulMultigradedComplex

private lemma decompose_koszulModuleDifferential (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (k : ℕ)
    [DirectSum.Decomposition (koszulModulePiece ℳ (k + 1))]
    [DirectSum.Decomposition (koszulModulePiece ℳ k)] (a : Fin n →₀ ℤ)
    (y : ⋀[MvPolynomial (Fin n) K]^(k + 1) (Fin n → MvPolynomial (Fin n) K)
      ⊗[MvPolynomial (Fin n) K] N) :
    koszulModuleDifferential (Fintype.linearCombination (MvPolynomial (Fin n) K)
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N k
      (DirectSum.decompose (koszulModulePiece ℳ (k + 1)) y a : _) =
    (DirectSum.decompose (koszulModulePiece ℳ k)
      (koszulModuleDifferential (Fintype.linearCombination (MvPolynomial (Fin n) K)
        (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N k y) a : _) :=
  DirectSum.map_decompose_shift (koszulModulePiece ℳ (k + 1)) (koszulModulePiece ℳ k)
    (koszulModuleDifferential (Fintype.linearCombination (MvPolynomial (Fin n) K)
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N k).toAddMonoidHom
    id Function.injective_id
    (fun _ _ hz ↦ koszulModuleDifferential_mem_koszulModulePiece ℳ hz) a y

private lemma koszulModuleComplex_exact_of_multigraded (ℳ : (Fin n →₀ ℤ) → Submodule K N)
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (k : ℕ)
    [DirectSum.Decomposition (koszulModulePiece ℳ k)]
    [DirectSum.Decomposition (koszulModulePiece ℳ (k + 1))]
    (hex : ∀ a : Fin n →₀ ℤ, LinearMap.ker (koszulMultigradedDifferential ℳ a k) =
      LinearMap.range (koszulMultigradedDifferential ℳ a (k + 1))) :
    Function.Exact
      (koszulModuleDifferential (Fintype.linearCombination (MvPolynomial (Fin n) K)
        (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N (k + 1))
      (koszulModuleDifferential (Fintype.linearCombination (MvPolynomial (Fin n) K)
        (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N k) := by
  classical
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    have hexists : ∀ a : Fin n →₀ ℤ, ∃ x_a : koszulModulePiece ℳ (k + 2) a,
        koszulMultigradedDifferential ℳ a (k + 1) x_a =
          DirectSum.decompose (koszulModulePiece ℳ (k + 1)) y a := fun a ↦ by
      have hker : DirectSum.decompose (koszulModulePiece ℳ (k + 1)) y a ∈
          LinearMap.ker (koszulMultigradedDifferential ℳ a k) := by
        rw [LinearMap.mem_ker]; refine Subtype.ext ?_
        rw [koszulMultigradedDifferential_apply, decompose_koszulModuleDifferential, hy,
          DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
      exact LinearMap.mem_range.mp ((hex a).le hker)
    choose x_a hx_a using hexists
    rw [LinearMap.mem_range]
    refine ⟨∑ a ∈ (DirectSum.decompose (koszulModulePiece ℳ (k + 1)) y).support, (x_a a : _), ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun a _ ↦ congrArg Subtype.val (hx_a a)).trans
      (DirectSum.sum_support_decompose (koszulModulePiece ℳ (k + 1)) y)
  · rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker, koszulModuleDifferential_koszulModuleDifferential]

/-- **Multigraded exactness criterion.** The coordinate Koszul complex `K(X; N)` is exact at
degree `k + 1` if and only if each multidegree-`a` subcomplex `K(X; N)_a` is exact at `k + 1`. -/
theorem exactAt_koszulModuleComplex_iff_forall_exactAt_koszulMultigradedComplex
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] (k : ℕ) :
    (koszulModuleComplex
        (Fintype.linearCombination (MvPolynomial (Fin n) K)
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).ExactAt (k + 1) ↔
      ∀ a : Fin n →₀ ℤ, (koszulMultigradedComplex ℳ a).ExactAt (k + 1) := by
  classical
  have : DirectSum.Decomposition (koszulModulePiece ℳ k) := koszulModulePieceDecomposition ℳ k
  have : DirectSum.Decomposition (koszulModulePiece ℳ (k + 1)) :=
    koszulModulePieceDecomposition ℳ (k + 1)
  have : DirectSum.Decomposition (koszulModulePiece ℳ (k + 2)) :=
    koszulModulePieceDecomposition ℳ (k + 2)
  rw [koszulModuleComplex.exactAt_succ_iff]
  simp_rw [koszulMultigradedComplex.exactAt_succ_iff]
  refine ⟨fun hex a ↦ ?_, fun hex ↦ ?_⟩
  · rw [LinearMap.exact_iff] at hex ⊢
    refine le_antisymm ?_ ?_
    · intro y hy
      have hy_ker : y.val ∈ LinearMap.ker
          (koszulModuleDifferential (Fintype.linearCombination (MvPolynomial (Fin n) K)
            (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N k) :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hy)
      rw [hex] at hy_ker
      obtain ⟨x, hx⟩ := hy_ker
      refine ⟨DirectSum.decompose (koszulModulePiece ℳ (k + 2)) x a, Subtype.ext ?_⟩
      rw [koszulMultigradedDifferential_apply, decompose_koszulModuleDifferential, hx]
      exact DirectSum.decompose_of_mem_same (koszulModulePiece ℳ (k + 1)) y.property
    · rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; ext; simp
  · simp_rw [LinearMap.exact_iff] at hex; exact koszulModuleComplex_exact_of_multigraded ℳ k hex

/-- Non-exactness of a multidegree-`a` subcomplex `koszulMultigradedComplex ℳ a` at degree `k + 1`
yields nontriviality of the `(k + 1)`-th Koszul homology module. -/
theorem nontrivial_koszulHomology_succ_of_not_exactAt
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ] {a : Fin n →₀ ℤ} {k : ℕ}
    (hnot : ¬ (koszulMultigradedComplex ℳ a).ExactAt (k + 1)) :
    Nontrivial
      ((koszulModuleComplex
        (Fintype.linearCombination (MvPolynomial (Fin n) K)
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology (k + 1)) := by
  rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    exactAt_koszulModuleComplex_iff_forall_exactAt_koszulMultigradedComplex ℳ k]
  exact fun h ↦ hnot (h a)

end PieceAndComplex

end MultigradedKoszul

/-! ### 3. Squarefree Monomial Ideal Factors and Depth Lower Bound -/

section IdealFactorKoszul

variable {K : Type u} [CommRing K]

/-- Graded scalar multiplication instance for `idealFactorMultigradedPiece K I J`. -/
instance instGradedSMulIdealFactorMultigradedPiece {σ : Type*}
    (I J : Ideal (MvPolynomial σ K)) :
    SetLike.GradedSMul (multigradedPiece K σ) (idealFactorMultigradedPiece K I J) where
  smul_mem _ _ _ _ hf hy := by
    rw [idealFactorMultigradedPiece_apply] at hy ⊢
    exact SetLike.GradedSMul.smul_mem hf hy

variable {n : ℕ}

private lemma idealFactor_eq_zero_of_mem_piece_of_neg {I J : Ideal (MvPolynomial (Fin n) K)}
    {a : Fin n →₀ ℤ} {y : idealFactor I J} (hy : y ∈ idealFactorMultigradedPiece K I J a)
    {j : Fin n} (hj : a j < 0) : y = 0 := by
  obtain ⟨x, hxI, hxa, rfl⟩ := mem_idealFactorMultigradedPiece_iff.mp hy
  have hx0 : x = 0 := eq_zero_of_mem_multigradedPiece_of_neg hxa hj
  have hx_sub : (⟨x, hxI⟩ :
      ↥(I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) = 0 := Subtype.ext hx0
  rw [hx_sub, Submodule.Quotient.mk_zero]

/-- Whenever `a : Fin n →₀ ℤ` has a negative coordinate, `koszulModulePiece` on `idealFactor I J`
is a subsingleton. -/
theorem subsingleton_koszulModulePiece_idealFactor_of_neg
    (I J : Ideal (MvPolynomial (Fin n) K)) (p : ℕ) {a : Fin n →₀ ℤ}
    (hneg : ∃ j : Fin n, a j < 0) :
    Subsingleton (koszulModulePiece (idealFactorMultigradedPiece K I J) p a) := by
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  suffices h0 : ∀ z ∈ koszulModulePiece (idealFactorMultigradedPiece K I J) p a, z = 0 by
    exact Subtype.ext ((h0 z₁.val z₁.property).trans (h0 z₂.val z₂.property).symm)
  intro z hz
  obtain ⟨j, hj⟩ := hneg
  apply (koszulCoeffEquiv K n (idealFactor I J) p).injective
  ext s
  rw [koszulCoeffEquiv_apply, koszulCoeffEquiv_apply, LinearMap.map_zero]
  refine idealFactor_eq_zero_of_mem_piece_of_neg (j := j)
    ((mem_koszulModulePiece_iff.mp hz) s) ?_
  have hnn := finsetExpInt_nonneg s.val j
  simp only [FunLike.coe_sub, Pi.sub_apply]
  omega

private lemma support_sub_single_one_of_two_le {α : Fin n →₀ ℕ} {j₀ : Fin n}
    (hα : 2 ≤ α j₀) :
    (α - Finsupp.single j₀ 1).support = α.support := by
  ext k
  simp only [Finsupp.mem_support_iff, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
  by_cases hkj : k = j₀
  · subst hkj; simp only [↓reduceIte]; omega
  · simp [hkj]

/-- For a squarefree monomial ideal `I`, dividing an exponent `α` with `2 ≤ α j₀` by `X j₀`
preserves membership of `monomial α c` in `I`. -/
theorem IsSquarefreeMonomialIdeal.monomial_sub_single_mem_of_two_le
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsSquarefreeMonomialIdeal I)
    {j₀ : Fin n} {α : Fin n →₀ ℕ} {c : K} (hα : monomial α c ∈ I) (h2 : 2 ≤ α j₀) :
    monomial (α - Finsupp.single j₀ 1) c ∈ I := by
  by_cases hc : c = 0
  · subst hc; simp [I.zero_mem]
  · have _ : Nontrivial K := ⟨⟨c, 0, hc⟩⟩
    have hmon : monomial α (1 : K) ∈ I :=
      isMonomialIdeal_iff.mp hI.isMonomialIdeal hα α (by simp [hc])
    have hsub := (hI.monomial_mem_congr_support (support_sub_single_one_of_two_le h2)).mpr hmon
    rw [show monomial (α - Finsupp.single j₀ 1) c =
        C c * monomial (α - Finsupp.single j₀ 1) 1 by rw [C_mul_monomial, mul_one]]
    exact I.mul_mem_left _ hsub

private noncomputable def polyDivX (j₀ : Fin n) :
    MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K :=
  (MvPolynomial.basisMonomials (Fin n) K).constr K fun α ↦
    if 2 ≤ α j₀ then monomial (α - Finsupp.single j₀ 1) 1 else 0

private lemma polyDivX_monomial (j₀ : Fin n) (α : Fin n →₀ ℕ) (c : K) :
    polyDivX j₀ (monomial α c) =
      if 2 ≤ α j₀ then monomial (α - Finsupp.single j₀ 1) c else 0 := by
  have hcm : monomial α c = c • MvPolynomial.basisMonomials (Fin n) K α := by
    rw [coe_basisMonomials, ← algebraMap_smul (MvPolynomial (Fin n) K) c, algebraMap_eq,
      smul_eq_mul, C_mul_monomial, mul_one]
  rw [hcm, map_smul, polyDivX, Module.Basis.constr_basis]
  split_ifs
  · rw [← algebraMap_smul (MvPolynomial (Fin n) K) c, algebraMap_eq, smul_eq_mul,
      C_mul_monomial, mul_one]
  · simp

private lemma polyDivX_mem_ideal_of_squarefree {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (j₀ : Fin n) {f : MvPolynomial (Fin n) K}
    (hf : f ∈ I) : polyDivX (K := K) j₀ f ∈ I := by
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [Subsingleton.elim (polyDivX j₀ f) 0]; exact I.zero_mem
  · rw [f.as_sum, map_sum]; refine Ideal.sum_mem I fun α hα ↦ ?_; rw [polyDivX_monomial]
    split_ifs with h2
    · have hmon : monomial α (1 : K) ∈ I := isMonomialIdeal_iff.mp hI.isMonomialIdeal hf α hα
      have hterm : monomial α (f.coeff α) ∈ I := by
        rw [← mul_one (f.coeff α), ← C_mul_monomial]; exact I.mul_mem_left _ hmon
      exact hI.monomial_sub_single_mem_of_two_le hterm h2
    · exact I.zero_mem

private lemma polyDivX_X_mul_of_ne {j₀ k : Fin n} (hkj : k ≠ j₀) (x : MvPolynomial (Fin n) K) :
    polyDivX j₀ (MvPolynomial.X k * x) = MvPolynomial.X k * polyDivX j₀ x := by
  induction x using MvPolynomial.induction_on' with
  | monomial α c =>
    have hmul : (MvPolynomial.X k : MvPolynomial (Fin n) K) * monomial α c =
        monomial (α + Finsupp.single k 1) c := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    rw [hmul, polyDivX_monomial, polyDivX_monomial,
      show (α + Finsupp.single k (1 : ℕ)) j₀ = α j₀ by simp [hkj]]
    split_ifs with h2
    · rw [X, monomial_mul_monomial, one_mul]; refine congrArg (monomial · c) ?_; ext j
      simp only [Finsupp.coe_tsub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_apply]
      by_cases hj : j = j₀
      · subst hj; simp [hkj.symm]
      · by_cases hkj_eq : j = k
        · subst hkj_eq; simp [hkj, add_comm]
        · simp [hj, hkj_eq]
    · simp
  | add p q hp hq => rw [mul_add, map_add, map_add, mul_add, hp, hq]

/-- `K`-linear division-by-`X j₀` endomorphism on `idealFactor I J` for squarefree monomial
ideals `I, J`, sending `[x^α]` to `[x^{α - e_{j₀}}]` when `2 ≤ α j₀` and to `0` otherwise. -/
noncomputable def idealFactorDivX {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (j₀ : Fin n) :
    idealFactor I J →ₗ[K] idealFactor I J :=
  let fI : ↥(I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) →ₗ[K]
      ↥(I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) :=
    { toFun := fun x ↦ ⟨polyDivX j₀ x.val, polyDivX_mem_ideal_of_squarefree hI j₀ x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (polyDivX j₀) x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (polyDivX j₀) c x.val) }
  Submodule.mapQ
    ((Submodule.comap (I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)).subtype
      (J : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))).restrictScalars K)
    ((Submodule.comap (I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)).subtype
      (J : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))).restrictScalars K)
    fI fun _ hx ↦ polyDivX_mem_ideal_of_squarefree hJ j₀ hx

/-- Evaluation of `idealFactorDivX` on a monomial residue class. -/
@[simp]
theorem idealFactorDivX_mk_monomial {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (j₀ : Fin n)
    {α : Fin n →₀ ℕ} {c : K} (hα : monomial α c ∈ I) :
    idealFactorDivX hI hJ j₀ (Submodule.Quotient.mk ⟨monomial α c, hα⟩) =
      if h : 2 ≤ α j₀ then
        Submodule.Quotient.mk ⟨monomial (α - Finsupp.single j₀ 1) c,
          hI.monomial_sub_single_mem_of_two_le hα h⟩
      else 0 := by
  change (Submodule.Quotient.mk ⟨polyDivX j₀ (monomial α c), _⟩ : idealFactor I J) = _
  split_ifs with h2
  · congr 1; exact Subtype.ext (by simp [polyDivX_monomial, h2])
  · rw [← Submodule.Quotient.mk_zero]; congr 1
    exact Subtype.ext (by simp [polyDivX_monomial, h2])

private lemma exists_monomial_of_mem_idealFactorPiece {I J : Ideal (MvPolynomial (Fin n) K)}
    {a : Fin n →₀ ℤ} (ha : ∀ j : Fin n, 0 ≤ a j) {y : idealFactor I J}
    (hy : y ∈ idealFactorMultigradedPiece K I J a) :
    ∃ (α : Fin n →₀ ℕ) (c : K) (h : monomial α c ∈ I),
      a = natToIntMultigrade α ∧ y = Submodule.Quotient.mk ⟨monomial α c, h⟩ := by
  obtain ⟨x, hxI, hxa, rfl⟩ := mem_idealFactorMultigradedPiece_iff.mp hy
  obtain ⟨α, rfl⟩ := mem_range_natToIntMultigrade_iff.mpr ha
  have hxm := eq_monomial_of_mem_multigradedPiece hxa
  exact ⟨α, x.coeff α, hxm ▸ hxI, rfl, congrArg Submodule.Quotient.mk (Subtype.ext hxm)⟩

/-- `idealFactorDivX hI hJ j₀` maps `idealFactorMultigradedPiece K I J a` into
`idealFactorMultigradedPiece K I J (a - Finsupp.single j₀ 1)`. -/
theorem idealFactorDivX_mem_piece {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (j₀ : Fin n)
    {a : Fin n →₀ ℤ} {y : idealFactor I J} (hy : y ∈ idealFactorMultigradedPiece K I J a) :
    idealFactorDivX hI hJ j₀ y ∈
      idealFactorMultigradedPiece K I J (a - Finsupp.single j₀ 1) := by
  by_cases ha : ∀ j : Fin n, 0 ≤ a j
  · obtain ⟨α, c, hα, rfl, rfl⟩ := exists_monomial_of_mem_idealFactorPiece ha hy
    rw [idealFactorDivX_mk_monomial]; split_ifs with h2
    · refine mem_idealFactorMultigradedPiece_iff.mpr ⟨_, _, ?_, rfl⟩
      have hdeg : natToIntMultigrade (α - Finsupp.single j₀ 1) =
          natToIntMultigrade α - Finsupp.single j₀ 1 := by
        ext k; simp only [natToIntMultigrade_apply, Finsupp.coe_tsub, FunLike.coe_sub,
          Pi.sub_apply, Finsupp.single_apply]
        by_cases hkj : k = j₀
        · subst hkj; simp; omega
        · simp [hkj]
      exact hdeg ▸ monomial_mem_multigradedPiece _ _
    · exact Submodule.zero_mem _
  · push Not at ha; obtain ⟨j, hj⟩ := ha
    rw [idealFactor_eq_zero_of_mem_piece_of_neg hy hj, map_zero]; exact Submodule.zero_mem _

/-- For `k ≠ j₀`, `idealFactorDivX hI hJ j₀` commutes with multiplication by `X k`. -/
theorem idealFactorDivX_X_smul_of_ne {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) {j₀ k : Fin n}
    (hkj : k ≠ j₀) (y : idealFactor I J) :
    idealFactorDivX hI hJ j₀ ((MvPolynomial.X k : MvPolynomial (Fin n) K) • y) =
      (MvPolynomial.X k : MvPolynomial (Fin n) K) • idealFactorDivX hI hJ j₀ y := by
  induction y using Submodule.Quotient.induction_on with | H x =>
  let xk : MvPolynomial (Fin n) K := MvPolynomial.X k
  rw [← Submodule.Quotient.mk_smul]
  have hL : idealFactorDivX hI hJ j₀ (Submodule.Quotient.mk (xk • x)) =
      Submodule.Quotient.mk ⟨polyDivX j₀ (xk * x.val),
        polyDivX_mem_ideal_of_squarefree hI j₀ (I.mul_mem_left _ x.property)⟩ := by
    change (Submodule.Quotient.mk ⟨polyDivX j₀ (xk • x.val), _⟩ : idealFactor I J) = _
    simp only [smul_eq_mul]
  have hR : xk • idealFactorDivX hI hJ j₀ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨xk * polyDivX j₀ x.val,
        I.mul_mem_left _ (polyDivX_mem_ideal_of_squarefree hI j₀ x.property)⟩ := by
    change xk • (Submodule.Quotient.mk ⟨polyDivX j₀ x.val, _⟩ : idealFactor I J) = _
    rw [← Submodule.Quotient.mk_smul]
    change (Submodule.Quotient.mk ⟨xk • polyDivX j₀ x.val, _⟩ : idealFactor I J) = _
    simp only [smul_eq_mul]
  rw [hL, hR]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (polyDivX_X_mul_of_ne hkj x.val))

/-- On `idealFactorMultigradedPiece K I J a` with `1 ≤ a j₀`, `idealFactorDivX j₀` is left
inverse to multiplication by `X j₀`. -/
theorem idealFactorDivX_X_smul_self_of_one_le {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) {j₀ : Fin n}
    {a : Fin n →₀ ℤ} (ha : 1 ≤ a j₀) {y : idealFactor I J}
    (hy : y ∈ idealFactorMultigradedPiece K I J a) :
    idealFactorDivX hI hJ j₀ ((MvPolynomial.X j₀ : MvPolynomial (Fin n) K) • y) = y := by
  by_cases ha_nn : ∀ j : Fin n, 0 ≤ a j
  · obtain ⟨α, c, hα, rfl, rfl⟩ := exists_monomial_of_mem_idealFactorPiece ha_nn hy
    have hαj₀ : 1 ≤ α j₀ := Int.ofNat_le.mp (by simpa using ha)
    have hmul : (MvPolynomial.X j₀ : MvPolynomial (Fin n) K) * monomial α c =
        monomial (α + Finsupp.single j₀ 1) c := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    rw [← Submodule.Quotient.mk_smul]
    have hsmul : (MvPolynomial.X j₀ : MvPolynomial (Fin n) K) •
        (⟨monomial α c, hα⟩ :
          ↥(I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) =
        ⟨monomial (α + Finsupp.single j₀ 1) c, hmul ▸ I.mul_mem_left _ hα⟩ := Subtype.ext hmul
    rw [hsmul, idealFactorDivX_mk_monomial]
    have h2 : 2 ≤ (α + Finsupp.single j₀ (1 : ℕ)) j₀ := by
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
    simp only [h2, ↓reduceDIte]
    congr 1; exact Subtype.ext (congrArg (monomial · c) (by ext j; simp))
  · push Not at ha_nn; obtain ⟨j, hj⟩ := ha_nn
    rw [idealFactor_eq_zero_of_mem_piece_of_neg hy hj, smul_zero, map_zero]

/-- On `idealFactorMultigradedPiece K I J a` with `2 ≤ a j₀`, `idealFactorDivX j₀` is right
inverse to multiplication by `X j₀`. -/
theorem X_smul_idealFactorDivX_of_two_le {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) {j₀ : Fin n}
    {a : Fin n →₀ ℤ} (ha : 2 ≤ a j₀) {y : idealFactor I J}
    (hy : y ∈ idealFactorMultigradedPiece K I J a) :
    (MvPolynomial.X j₀ : MvPolynomial (Fin n) K) • idealFactorDivX hI hJ j₀ y = y := by
  by_cases ha_nn : ∀ j : Fin n, 0 ≤ a j
  · obtain ⟨α, c, hα, rfl, rfl⟩ := exists_monomial_of_mem_idealFactorPiece ha_nn hy
    have hαj₀ : 2 ≤ α j₀ := Int.ofNat_le.mp (by simpa using ha)
    rw [idealFactorDivX_mk_monomial]; simp only [hαj₀, ↓reduceDIte, ← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext
    change MvPolynomial.X j₀ * monomial (α - Finsupp.single j₀ 1) c = monomial α c
    rw [X, monomial_mul_monomial, one_mul]; refine congrArg (monomial · c) ?_; ext j
    simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hjj₀ : j = j₀
    · subst hjj₀; simp; omega
    · simp [hjj₀]
  · push Not at ha_nn; obtain ⟨j, hj⟩ := ha_nn
    rw [idealFactor_eq_zero_of_mem_piece_of_neg hy hj, map_zero, smul_zero]

private noncomputable def koszulHomotopyAux {N : Type w} [AddCommGroup N] [Module K N]
    [Module (MvPolynomial (Fin n) K) N] [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) (j₀ : Fin n) (divX : N →ₗ[K] N)
    (hdiv_mem : ∀ {b : Fin n →₀ ℤ} {y : N}, y ∈ ℳ b → divX y ∈ ℳ (b - Finsupp.single j₀ 1))
    (a : Fin n →₀ ℤ) (p : ℕ) :
    koszulModulePiece ℳ p a →ₗ[K] koszulModulePiece ℳ (p + 1) a :=
  let S := MvPolynomial (Fin n) K; let b := Pi.basisFun S (Fin n)
  { toFun := fun z ↦
      ⟨∑ s : Set.powersetCard (Fin n) p,
        if hj : j₀ ∈ s.val then 0 else
          (ExteriorAlgebra.basisEraseSign j₀ (insert j₀ s.val) : ℤ) •
            (b.exteriorPower (p + 1) (Set.powersetCard.ofCard (s := insert j₀ s.val)
              (by rw [Finset.card_insert_of_notMem hj, s.prop])) ⊗ₜ[S]
              divX (koszulCoeffProj K n N p s z.val)),
      by
        rw [mem_koszulModulePiece_iff]; intro t; rw [map_sum]
        refine Submodule.sum_mem _ fun s _ ↦ ?_
        by_cases hjs : j₀ ∈ s.val
        · simp [hjs]
        · simp only [hjs, ↓reduceDIte, map_zsmul]; refine zsmul_mem ?_ _
          rw [koszulCoeffProj_basis_tmul]
          split_ifs with hst
          · have htdeg : a - finsetExpInt t.val =
                (a - finsetExpInt s.val) - Finsupp.single j₀ 1 := by
              rw [← hst, Set.powersetCard.val_ofCard, finsetExpInt_insert_of_notMem hjs]; abel
            exact htdeg ▸ hdiv_mem ((mem_koszulModulePiece_iff.mp z.property) s)
          · exact Submodule.zero_mem _⟩
    map_add' := fun z₁ z₂ ↦ by
      ext; simp only [Submodule.coe_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp [map_add, TensorProduct.tmul_add, smul_add]
    map_smul' := fun c z ↦ by
      ext; simp only [RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hjs
      · simp
      · simp only [LinearMap.map_smul_of_tower]
        rw [← IsScalarTower.algebraMap_smul S c, TensorProduct.tmul_smul,
          IsScalarTower.algebraMap_smul S c, smul_comm] }

private lemma koszulCoeffProj_koszulHomotopyAux {N : Type w} [AddCommGroup N] [Module K N]
    [Module (MvPolynomial (Fin n) K) N] [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) (j₀ : Fin n) (divX : N →ₗ[K] N)
    (hdiv_mem : ∀ {b : Fin n →₀ ℤ} {y : N}, y ∈ ℳ b → divX y ∈ ℳ (b - Finsupp.single j₀ 1))
    (a : Fin n →₀ ℤ) (p : ℕ) (z : koszulModulePiece ℳ p a)
    (t : Set.powersetCard (Fin n) (p + 1)) :
    koszulCoeffProj K n N (p + 1) t (koszulHomotopyAux ℳ j₀ divX hdiv_mem a p z).val =
      if hj : j₀ ∈ t.val then
        (ExteriorAlgebra.basisEraseSign j₀ t.val : ℤ) •
          divX (koszulCoeffProj K n N p (Set.powersetCard.ofCard (s := t.val.erase j₀)
            (by simp [Finset.card_erase_of_mem hj, Set.powersetCard.card_eq])) z.val)
      else 0 := by
  change koszulCoeffProj K n N (p + 1) t (∑ s, _) = _; rw [map_sum]
  by_cases hj : j₀ ∈ t.val
  · simp only [hj, ↓reduceDIte]
    let s₀ : Set.powersetCard (Fin n) p := Set.powersetCard.ofCard (s := t.val.erase j₀)
      (by simp [Finset.card_erase_of_mem hj, Set.powersetCard.card_eq])
    have hjs₀ : j₀ ∉ s₀.val := by simp [s₀]
    rw [Finset.sum_eq_single s₀]
    · simp only [hjs₀, ↓reduceDIte, map_zsmul, koszulCoeffProj_basis_tmul]
      have hins : Set.powersetCard.ofCard (s := insert j₀ s₀.val)
          (by rw [Finset.card_insert_of_notMem hjs₀, s₀.prop]) = t := by
        ext k; simp [s₀, Finset.insert_erase hj]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hins h)]
      dsimp only [s₀]; rw [Set.powersetCard.val_ofCard, Finset.insert_erase hj]
    · intro s _ hs0
      by_cases hjs : j₀ ∈ s.val
      · simp [hjs]
      · simp only [hjs, ↓reduceDIte, map_zsmul, koszulCoeffProj_basis_tmul]
        have hne : Set.powersetCard.ofCard (s := insert j₀ s.val)
            (by rw [Finset.card_insert_of_notMem hjs, s.prop]) ≠ t := fun heq ↦ hs0 <| by
          ext k; have hk := congrArg (fun u : Set.powersetCard (Fin n) (p + 1) ↦ k ∈ u.val) heq
          simp only [Set.powersetCard.val_ofCard, Finset.mem_insert, s₀, Finset.mem_erase] at hk ⊢
          by_cases hkj : k = j₀
          · subst hkj; simp [hjs]
          · simpa [hkj] using hk
        simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
  · simp only [hj, ↓reduceDIte]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hjs : j₀ ∈ s.val
    · simp [hjs]
    · simp only [hjs, ↓reduceDIte, map_zsmul, koszulCoeffProj_basis_tmul]
      have hne : Set.powersetCard.ofCard (s := insert j₀ s.val)
          (by rw [Finset.card_insert_of_notMem hjs, s.prop]) ≠ t := fun heq ↦ hj (heq ▸ by simp)
      simp [hne]

private lemma basisEraseSign_homotopy_cancel {i j₀ : Fin n} (hij : i ≠ j₀)
    {t : Finset (Fin n)} (hit : i ∉ t) (hj₀t : j₀ ∈ t) :
    (ExteriorAlgebra.basisEraseSign i (insert i t) : ℤ) *
        (ExteriorAlgebra.basisEraseSign j₀ (insert i t) : ℤ) +
      (ExteriorAlgebra.basisEraseSign j₀ t : ℤ) *
        (ExteriorAlgebra.basisEraseSign i (insert i (t.erase j₀)) : ℤ) = 0 := by
  simp only [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  rcases lt_trichotomy i j₀ with hlt | rfl | hgt
  · have h1 : (insert i t).filter (· < i) = (insert i (t.erase j₀)).filter (· < i) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      exact and_congr_left fun hki ↦ or_congr_right (by simp [(hki.trans hlt).ne])
    have h2 : (insert i t).filter (· < j₀) = insert i (t.filter (· < j₀)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h, hlt'⟩ ↦ h.elim Or.inl fun hk ↦ Or.inr ⟨hk, hlt'⟩,
        fun h ↦ h.elim (fun he ↦ ⟨Or.inl he, he ▸ hlt⟩) fun ⟨hk, hlt'⟩ ↦ ⟨Or.inr hk, hlt'⟩⟩
    have hi_not : i ∉ t.filter (· < j₀) := fun h ↦ hit (Finset.mem_filter.mp h).1
    rw [h1, h2, Finset.card_insert_of_notMem hi_not]
    simp only [pow_succ, Units.val_mul, Units.val_neg, Units.val_one]; ring
  · exact absurd rfl hij
  · have h1 : (insert i t).filter (· < i) =
        insert j₀ ((insert i (t.erase j₀)).filter (· < i)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      by_cases hkj : k = j₀
      · subst hkj; simp [hj₀t, hgt]
      · simp [hkj]
    have hj_not : j₀ ∉ (insert i (t.erase j₀)).filter (· < i) := by simp [hij.symm]
    have h2 : (insert i t).filter (· < j₀) = t.filter (· < j₀) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_insert]
      exact and_congr_left fun hkj ↦ by simp [(hkj.trans hgt).ne]
    rw [h1, Finset.card_insert_of_notMem hj_not, h2]
    simp only [pow_succ, Units.val_mul, Units.val_neg, Units.val_one]; ring

private lemma finset_sum_add_eq_single {M : Type*} [AddCommMonoid M] (j₀ : Fin n)
    {f g : Fin n → M} {val : M} (hj₀ : f j₀ + g j₀ = val) (hne : ∀ i ≠ j₀, f i + g i = 0) :
    (∑ i : Fin n, f i) + (∑ i : Fin n, g i) = val := by
  rw [← Finset.sum_add_distrib]
  trans ∑ i : Fin n, if i = j₀ then val else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with h <;> [exact h ▸ hj₀; exact hne i h]
  · simp

private lemma finset_sum_eq_single_val {M : Type*} [AddCommMonoid M] (j₀ : Fin n)
    {f : Fin n → M} {val : M} (hj₀ : f j₀ = val) (hne : ∀ i ≠ j₀, f i = 0) :
    ∑ i : Fin n, f i = val := by
  trans ∑ i : Fin n, if i = j₀ then val else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with h <;> [exact h ▸ hj₀; exact hne i h]
  · simp

private lemma unit_zsmul_zsmul {M : Type*} [AddCommGroup M] (u : ℤˣ) (y : M) :
    (u : ℤ) • ((u : ℤ) • y) = y := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]

private lemma zsmul_X_zsmul {N : Type w} [AddCommGroup N] [Module (MvPolynomial (Fin n) K) N]
    (c₁ c₂ : ℤ) (i : Fin n) (y : N) :
    c₁ • ((MvPolynomial.X i : MvPolynomial (Fin n) K) • (c₂ • y)) =
      (c₁ * c₂) • ((MvPolynomial.X i : MvPolynomial (Fin n) K) • y) := by
  rw [smul_comm (MvPolynomial.X i : MvPolynomial (Fin n) K) c₂ y, smul_smul]

private lemma zsmul_linearMap_sum {N : Type w} [AddCommGroup N] [Module K N]
    (f : N →ₗ[K] N) (c : ℤ) (g : Fin n → N) :
    c • f (∑ i : Fin n, g i) = ∑ i : Fin n, c • f (g i) := by
  rw [map_sum, Finset.smul_sum]

private lemma homotopy_add_coord_of_mem {N : Type w} [AddCommGroup N] [Module K N]
    [Module (MvPolynomial (Fin n) K) N] [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ]
    {a : Fin n →₀ ℤ} {j₀ : Fin n} (ha : 2 ≤ a j₀) (divX : N →ₗ[K] N)
    (hdiv_mem : ∀ {b : Fin n →₀ ℤ} {y : N}, y ∈ ℳ b → divX y ∈ ℳ (b - Finsupp.single j₀ 1))
    (hdiv_ne : ∀ {k : Fin n}, k ≠ j₀ → ∀ y : N,
      divX ((MvPolynomial.X k : MvPolynomial (Fin n) K) • y) =
        (MvPolynomial.X k : MvPolynomial (Fin n) K) • divX y)
    (hdiv_self : ∀ {b : Fin n →₀ ℤ} {y : N},
      1 ≤ b j₀ → y ∈ ℳ b → divX ((MvPolynomial.X j₀ : MvPolynomial (Fin n) K) • y) = y)
    (k : ℕ) (z : koszulModulePiece ℳ (k + 1) a)
    {t : Set.powersetCard (Fin n) (k + 1)} (hj : j₀ ∈ t.val) :
    koszulCoeffProj K n N (k + 1) t
        (koszulMultigradedDifferential ℳ a (k + 1)
          (koszulHomotopyAux ℳ j₀ divX hdiv_mem a (k + 1) z) +
        koszulHomotopyAux ℳ j₀ divX hdiv_mem a k
          (koszulMultigradedDifferential ℳ a k z)).val =
      koszulCoeffProj K n N (k + 1) t z.val := by
  rw [Submodule.coe_add, map_add, koszulMultigradedDifferential_apply,
    koszulCoeffProj_koszulHomotopyAux]
  simp only [hj, ↓reduceDIte]
  rw [koszulCoeffProj_koszulModuleDifferential, koszulMultigradedDifferential_apply,
    koszulCoeffProj_koszulModuleDifferential, zsmul_linearMap_sum divX]
  refine finset_sum_add_eq_single j₀ ?_ fun i hij ↦ ?_
  · simp only [hj, ↓reduceDIte, zero_add, Set.powersetCard.val_ofCard, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, Finset.insert_erase hj, map_zsmul]
    rw [koszulCoeffProj_congr (s₂ := t) (by simp) z.val, unit_zsmul_zsmul]
    have ha1 : 1 ≤ (a - finsetExpInt t.val) j₀ := by
      simp only [FunLike.coe_sub, Pi.sub_apply, finsetExpInt_apply, hj, ↓reduceIte]; omega
    exact hdiv_self ha1 ((mem_koszulModulePiece_iff.mp z.property) t)
  · by_cases hit : i ∈ t.val
    · simp only [hit, ↓reduceDIte, Set.powersetCard.val_ofCard, Finset.mem_erase, hij,
        ne_eq, not_false_eq_true, true_and, map_zero, smul_zero, add_zero]
    · simp only [hit, ↓reduceDIte, Set.powersetCard.val_ofCard, Finset.mem_erase, and_false,
        koszulCoeffProj_koszulHomotopyAux, Finset.mem_insert, hj, or_true]
      let u : Set.powersetCard (Fin n) (k + 1) :=
        Set.powersetCard.ofCard (s := insert i (t.val.erase j₀))
          (by rw [Finset.card_insert_of_notMem (by simp [hit]),
                Finset.card_erase_of_mem hj, t.prop]; omega)
      have h1 : ∀ {s₁ : Set.powersetCard (Fin n) (k + 1)}, s₁.val = u.val →
          koszulCoeffProj K n N (k + 1) s₁ z.val = koszulCoeffProj K n N (k + 1) u z.val :=
        fun h ↦ koszulCoeffProj_congr h z.val
      rw [h1 (by
        ext m; simp only [Set.powersetCard.val_ofCard, Finset.mem_erase, Finset.mem_insert, u]
        exact ⟨fun ⟨hmj, hm⟩ ↦ hm.elim Or.inl fun hmt ↦ Or.inr ⟨hmj, hmt⟩,
          fun hm ↦ hm.elim (fun hmi ↦ ⟨hmi ▸ hij, Or.inl hmi⟩)
            fun ⟨hmj, hmt⟩ ↦ ⟨hmj, Or.inr hmt⟩⟩),
        h1 (by simp [u]), zsmul_X_zsmul, map_zsmul, hdiv_ne hij, smul_smul, ← add_zsmul]
      exact (congrArg (· • _) (basisEraseSign_homotopy_cancel hij hit hj)).trans (zero_zsmul _)

private lemma koszulMultigradedDifferential_homotopy_add {N : Type w} [AddCommGroup N]
    [Module K N] [Module (MvPolynomial (Fin n) K) N] [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ]
    {a : Fin n →₀ ℤ} {j₀ : Fin n} (ha : 2 ≤ a j₀) (divX : N →ₗ[K] N)
    (hdiv_mem : ∀ {b : Fin n →₀ ℤ} {y : N}, y ∈ ℳ b → divX y ∈ ℳ (b - Finsupp.single j₀ 1))
    (hdiv_ne : ∀ {k : Fin n}, k ≠ j₀ → ∀ y : N,
      divX ((MvPolynomial.X k : MvPolynomial (Fin n) K) • y) =
        (MvPolynomial.X k : MvPolynomial (Fin n) K) • divX y)
    (hdiv_self : ∀ {b : Fin n →₀ ℤ} {y : N},
      1 ≤ b j₀ → y ∈ ℳ b → divX ((MvPolynomial.X j₀ : MvPolynomial (Fin n) K) • y) = y)
    (hX_div : ∀ {b : Fin n →₀ ℤ} {y : N},
      2 ≤ b j₀ → y ∈ ℳ b → (MvPolynomial.X j₀ : MvPolynomial (Fin n) K) • divX y = y)
    (k : ℕ) (z : koszulModulePiece ℳ (k + 1) a) :
    koszulMultigradedDifferential ℳ a (k + 1)
        (koszulHomotopyAux ℳ j₀ divX hdiv_mem a (k + 1) z) +
      koszulHomotopyAux ℳ j₀ divX hdiv_mem a k
        (koszulMultigradedDifferential ℳ a k z) = z := by
  apply Subtype.ext; apply (koszulCoeffEquiv K n N (k + 1)).injective; ext t
  rw [koszulCoeffEquiv_apply, koszulCoeffEquiv_apply]
  by_cases hj : j₀ ∈ t.val
  · exact homotopy_add_coord_of_mem ℳ ha divX hdiv_mem hdiv_ne hdiv_self k z hj
  · rw [Submodule.coe_add, map_add, koszulMultigradedDifferential_apply,
      koszulCoeffProj_koszulHomotopyAux]
    simp only [hj, ↓reduceDIte, add_zero]
    rw [koszulCoeffProj_koszulModuleDifferential]
    refine finset_sum_eq_single_val j₀ ?_ fun i hij ↦ ?_
    · simp only [hj, ↓reduceDIte, koszulCoeffProj_koszulHomotopyAux,
        Set.powersetCard.val_ofCard, Finset.mem_insert_self]
      rw [koszulCoeffProj_congr (s₂ := t) (by simp [Finset.erase_insert hj]) z.val,
        zsmul_X_zsmul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
      have ha2 : 2 ≤ (a - finsetExpInt t.val) j₀ := by
        simp only [FunLike.coe_sub, Pi.sub_apply, finsetExpInt_apply, hj, ↓reduceIte]; omega
      exact hX_div ha2 ((mem_koszulModulePiece_iff.mp z.property) t)
    · by_cases hit : i ∈ t.val
      · simp only [hit, ↓reduceDIte]
      · simp only [hit, ↓reduceDIte, koszulCoeffProj_koszulHomotopyAux,
          Set.powersetCard.val_ofCard, Finset.mem_insert, hij.symm, hj, or_self, smul_zero]

/-- Whenever `∃ j₀, 2 ≤ a j₀`, the multigraded Koszul differentials on `idealFactor I J` are
exact at degree `k + 1`. -/
theorem exact_koszulMultigradedDifferential_idealFactor_of_two_le
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    {a : Fin n →₀ ℤ} (h2 : ∃ j₀ : Fin n, 2 ≤ a j₀) (k : ℕ) :
    Function.Exact
      (koszulMultigradedDifferential (idealFactorMultigradedPiece K I J) a (k + 1))
      (koszulMultigradedDifferential (idealFactorMultigradedPiece K I J) a k) := by
  obtain ⟨j₀, hj₀⟩ := h2
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_ ?_
  · intro z hz; rw [LinearMap.mem_ker] at hz
    refine ⟨koszulHomotopyAux (idealFactorMultigradedPiece K I J) j₀ (idealFactorDivX hI hJ j₀)
      (idealFactorDivX_mem_piece hI hJ j₀) a (k + 1) z, ?_⟩
    have hhom := koszulMultigradedDifferential_homotopy_add
      (idealFactorMultigradedPiece K I J) hj₀
      (idealFactorDivX hI hJ j₀) (idealFactorDivX_mem_piece hI hJ j₀)
      (fun hkj y ↦ idealFactorDivX_X_smul_of_ne hI hJ hkj y)
      (fun ha1 hy ↦ idealFactorDivX_X_smul_self_of_one_le hI hJ ha1 hy)
      (fun ha2 hy ↦ X_smul_idealFactorDivX_of_two_le hI hJ ha2 hy) k z
    rw [hz, map_zero, add_zero] at hhom; exact hhom
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, koszulMultigradedDifferential_koszulMultigradedDifferential]

/-- Whenever `∃ j₀, 2 ≤ a j₀`, `koszulMultigradedComplex (idealFactorMultigradedPiece K I J) a` is
exact at degree `k + 1`. -/
theorem exactAt_koszulMultigradedComplex_idealFactor_of_two_le
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    {a : Fin n →₀ ℤ} (h2 : ∃ j₀ : Fin n, 2 ≤ a j₀) (k : ℕ) :
    (koszulMultigradedComplex (idealFactorMultigradedPiece K I J) a).ExactAt (k + 1) := by
  rw [koszulMultigradedComplex.exactAt_succ_iff]
  exact exact_koszulMultigradedDifferential_idealFactor_of_two_le hI hJ h2 k

/-- For a squarefree monomial ideal `I` generated in degrees `≥ d`, any squarefree multidegree
`a : Fin n →₀ ℤ` (`0 ≤ a j ≤ 1`) has vanishing `koszulModulePiece` on `idealFactor I J` in
every homological degree `p : ℕ` with `n < d + p` (i.e. `(p : ℤ) > n - d`). -/
theorem subsingleton_koszulModulePiece_idealFactor_of_squarefree_of_lt
    {I : Ideal (MvPolynomial (Fin n) K)} (J : Ideal (MvPolynomial (Fin n) K))
    (hI : IsSquarefreeMonomialIdeal I) {d p : ℕ} (hd : IsGeneratedInDegreeGe I d)
    {a : Fin n →₀ ℤ} (ha : ∀ j : Fin n, 0 ≤ a j ∧ a j ≤ 1) (hp : n < d + p) :
    Subsingleton (koszulModulePiece (idealFactorMultigradedPiece K I J) p a) := by
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  suffices h0 : ∀ z ∈ koszulModulePiece (idealFactorMultigradedPiece K I J) p a, z = 0 by
    exact Subtype.ext ((h0 z₁.val z₁.property).trans (h0 z₂.val z₂.property).symm)
  intro z hz
  apply (koszulCoeffEquiv K n (idealFactor I J) p).injective; ext s
  rw [koszulCoeffEquiv_apply, koszulCoeffEquiv_apply, LinearMap.map_zero]
  have hs_mem := (mem_koszulModulePiece_iff.mp hz) s
  by_cases hneg : ∃ j : Fin n, (a - finsetExpInt s.val) j < 0
  · obtain ⟨j, hj⟩ := hneg; exact idealFactor_eq_zero_of_mem_piece_of_neg hs_mem hj
  · push Not at hneg
    let A : Finset (Fin n) := Finset.univ.filter fun j ↦ a j = 1
    have haA : a = finsetExpInt A := by
      ext j; rw [finsetExpInt_apply]; have := ha j
      split_ifs with hjA
      · exact (Finset.mem_filter.mp hjA).2
      · have hne : a j ≠ 1 := fun h1 ↦ hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩); omega
    have hsA : s.val ⊆ A := fun j hjs ↦ by
      have hnn := hneg j; have := (ha j).2
      simp only [FunLike.coe_sub, Pi.sub_apply, finsetExpInt_apply, hjs, ↓reduceIte] at hnn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hdeg : a - finsetExpInt s.val = natToIntMultigrade (finsetExp (A \ s.val)) := by
      rw [← finsetExpInt_def, finsetExpInt_sdiff hsA, haA]
    obtain ⟨x, hxI, hxa, hx_eq⟩ := mem_idealFactorMultigradedPiece_iff.mp hs_mem
    have hx_m := eq_monomial_of_mem_multigradedPiece (hdeg ▸ hxa)
    by_cases hc : x.coeff (finsetExp (A \ s.val)) = 0
    · have hx_sub : (⟨x, hxI⟩ :
          ↥(I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) = 0 :=
        Subtype.ext (hx_m.trans (by simp [hc]))
      rw [← hx_eq, hx_sub, Submodule.Quotient.mk_zero]
    · have _ : Nontrivial K := ⟨⟨0, x.coeff (finsetExp (A \ s.val)), Ne.symm hc⟩⟩
      have hmon : squarefreeMonomial K (A \ s.val) ∈ I := by
        rw [squarefreeMonomial_eq_monomial_finsetExp]
        exact isMonomialIdeal_iff.mp hI.isMonomialIdeal hxI _ (mem_support_iff.mpr hc)
      have hd_le := hI.isGeneratedInDegreeGe_iff.mp hd (A \ s.val) hmon
      have hA_le : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
      have hs_card : s.val.card = p := s.prop
      have hdiff_card := Finset.card_sdiff_of_subset hsA
      have hp_le := hs_card ▸ Finset.card_le_card hsA
      omega

private lemma exactAt_succ_of_subsingleton {N : Type w} [AddCommGroup N] [Module K N]
    [Module (MvPolynomial (Fin n) K) N] [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ]
    {a : Fin n →₀ ℤ} {k : ℕ} (hsub : Subsingleton (koszulModulePiece ℳ (k + 1) a)) :
    (koszulMultigradedComplex ℳ a).ExactAt (k + 1) := by
  rw [koszulMultigradedComplex.exactAt_succ_iff, LinearMap.exact_iff]
  refine le_antisymm (fun y _ ↦ ⟨0, Subsingleton.elim _ _⟩) ?_
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, koszulMultigradedDifferential_koszulMultigradedDifferential]

/-- **Graded depth lower bound for squarefree monomial ideal factors.** For squarefree monomial
ideals `I, J ⊆ MvPolynomial (Fin n) K` with `I` generated in degrees `≥ d`,
`(d : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J)`. -/
theorem le_mvPolyGradedDepth_idealFactor {n d : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hd : IsGeneratedInDegreeGe I d) :
    (d : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J) := by
  by_cases hdn : d ≤ n
  · rw [le_mvPolyGradedDepth_iff_subsingleton_koszulHomology hdn]
    intro p hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology]
    let _ : DirectSum.Decomposition (idealFactorMultigradedPiece K I J) :=
      idealFactorDecomposition hI.isMonomialIdeal hJ.isMonomialIdeal
    rw [exactAt_koszulModuleComplex_iff_forall_exactAt_koszulMultigradedComplex
      (idealFactorMultigradedPiece K I J) k]
    intro a
    by_cases hneg : ∃ j : Fin n, a j < 0
    · exact exactAt_succ_of_subsingleton _
        (subsingleton_koszulModulePiece_idealFactor_of_neg I J (k + 1) hneg)
    · push Not at hneg
      by_cases h2 : ∃ j₀ : Fin n, 2 ≤ a j₀
      · exact exactAt_koszulMultigradedComplex_idealFactor_of_two_le hI hJ h2 k
      · push Not at h2
        exact exactAt_succ_of_subsingleton _
          (subsingleton_koszulModulePiece_idealFactor_of_squarefree_of_lt J hI hd
            (fun j ↦ ⟨hneg j, by have := h2 j; omega⟩) (by omega))
  · suffices Subsingleton (idealFactor I J) by
      rw [mvPolyGradedDepth_of_subsingleton]; exact le_top
    rcases subsingleton_or_nontrivial K with _ | _
    · infer_instance
    · have hIbot : I = ⊥ := by
        obtain ⟨s, hs⟩ := isSquarefreeMonomialIdeal_iff.mp hI
        rw [hs, eq_bot_iff, Ideal.span_le]; rintro _ ⟨A, hAs, rfl⟩
        have hdA := hI.isGeneratedInDegreeGe_iff.mp hd A (hs ▸ Ideal.subset_span ⟨A, hAs, rfl⟩)
        have hAn : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
        omega
      exact ⟨fun y₁ y₂ ↦ by
        induction y₁ using Submodule.Quotient.induction_on with | H x₁ =>
        induction y₂ using Submodule.Quotient.induction_on with | H x₂ =>
        exact congrArg Submodule.Quotient.mk (Subtype.ext
          ((Ideal.mem_bot.mp (hIbot ▸ x₁.property)).trans
            (Ideal.mem_bot.mp (hIbot ▸ x₂.property)).symm))⟩

end IdealFactorKoszul

/-! ### 4. Concrete `Fin 2` and `Fin 3` Witnesses over `ℚ` -/

section Witnesses

/-- The monomial ideal `(X₀) ⊆ ℚ[X₀, X₁]`. -/
noncomputable def varZeroIdealFinTwo : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span (squarefreeMonomial ℚ '' ({{0}} : Set (Finset (Fin 2))))

/-- Definitional unfolding of `MvPolynomial.varZeroIdealFinTwo`. -/
lemma varZeroIdealFinTwo_def : varZeroIdealFinTwo =
    Ideal.span (squarefreeMonomial ℚ '' ({{0}} : Set (Finset (Fin 2)))) := by rfl

/-- The monomial ideal `(X₀ X₁) ⊆ ℚ[X₀, X₁]`. -/
noncomputable def prodIdealFinTwo : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span (squarefreeMonomial ℚ '' ({{0, 1}} : Set (Finset (Fin 2))))

/-- Definitional unfolding of `MvPolynomial.prodIdealFinTwo`. -/
lemma prodIdealFinTwo_def : prodIdealFinTwo =
    Ideal.span (squarefreeMonomial ℚ '' ({{0, 1}} : Set (Finset (Fin 2)))) := by rfl

private lemma isSquarefree_varZeroIdealFinTwo : IsSquarefreeMonomialIdeal varZeroIdealFinTwo :=
  varZeroIdealFinTwo_def ▸ isSquarefreeMonomialIdeal_span_image _

private lemma isSquarefree_prodIdealFinTwo : IsSquarefreeMonomialIdeal prodIdealFinTwo :=
  prodIdealFinTwo_def ▸ isSquarefreeMonomialIdeal_span_image _

private lemma isGeneratedInDegreeGe_one_varZeroIdealFinTwo :
    IsGeneratedInDegreeGe varZeroIdealFinTwo 1 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{0}}, by rintro A rfl; decide, varZeroIdealFinTwo_def⟩).2

private lemma isGeneratedInDegreeGe_two_prodIdealFinTwo :
    IsGeneratedInDegreeGe prodIdealFinTwo 2 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{0, 1}}, by rintro A rfl; decide, prodIdealFinTwo_def⟩).2

private lemma sing0_notMem_prodIdealFinTwo :
    squarefreeMonomial ℚ ({0} : Finset (Fin 2)) ∉ prodIdealFinTwo := fun hmem ↦ by
  have hle := isSquarefree_prodIdealFinTwo.isGeneratedInDegreeGe_iff.mp
    isGeneratedInDegreeGe_two_prodIdealFinTwo {0} hmem; revert hle; decide

private lemma not_exactAt_one_of_single_mem_fin
    {m : ℕ} {I J : Ideal (MvPolynomial (Fin m) ℚ)}
    (hI : IsSquarefreeMonomialIdeal I) {d : ℕ} (hd : IsGeneratedInDegreeGe I d)
    (hm : m < d + 2) {j₀ : Fin m} {A B : Finset (Fin m)}
    (hB : B = A.erase j₀) (hA : A = Finset.univ)
    (hBI : squarefreeMonomial ℚ B ∈ I) (hAJ : squarefreeMonomial ℚ A ∈ J)
    (hBJ : squarefreeMonomial ℚ B ∉ J) :
    ¬ (koszulMultigradedComplex (idealFactorMultigradedPiece ℚ I J)
        (finsetExpInt A)).ExactAt 1 := by
  rw [koszulMultigradedComplex.exactAt_succ_iff, LinearMap.exact_iff]; intro hex
  let S := MvPolynomial (Fin m) ℚ; let ℳ := idealFactorMultigradedPiece ℚ I J
  let b := Pi.basisFun S (Fin m)
  let t0 : Set.powersetCard (Fin m) 1 :=
    Set.powersetCard.ofCard (s := ({j₀} : Finset (Fin m))) (Finset.card_singleton j₀)
  let yB : idealFactor I J := Submodule.Quotient.mk ⟨squarefreeMonomial ℚ B, hBI⟩
  have hyB_ne : yB ≠ 0 := fun h0 ↦
    hBJ (by rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0)
  have hyB_mem : yB ∈ ℳ (finsetExpInt A - finsetExpInt t0.val) := by
    have htA : t0.val ⊆ A := fun k _ ↦ hA ▸ Finset.mem_univ k
    have hdiff : A \ t0.val = B := by
      rw [hB]; ext k; simp [t0, Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [← finsetExpInt_sdiff htA, hdiff, finsetExpInt_def]
    refine mem_idealFactorMultigradedPiece_iff.mpr ⟨squarefreeMonomial ℚ B, hBI, ?_, rfl⟩
    rw [squarefreeMonomial_eq_monomial_finsetExp]; exact monomial_mem_multigradedPiece _ _
  let z : koszulModulePiece ℳ 1 (finsetExpInt A) :=
    ⟨b.exteriorPower 1 t0 ⊗ₜ[S] yB, (mem_koszulModulePiece_iff).mpr fun s ↦ by
      rw [koszulCoeffProj_basis_tmul]
      split_ifs with hst <;> [exact hst ▸ hyB_mem; exact Submodule.zero_mem _]⟩
  have hz_ker : z ∈ LinearMap.ker (koszulMultigradedDifferential ℳ (finsetExpInt A) 0) := by
    rw [LinearMap.mem_ker]; apply Subtype.ext; rw [koszulMultigradedDifferential_apply]
    apply (koszulCoeffEquiv ℚ m (idealFactor I J) 0).injective; ext s0
    rw [Submodule.coe_zero, koszulCoeffEquiv_apply, koszulCoeffEquiv_apply, map_zero,
      koszulCoeffProj_koszulModuleDifferential]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_not : i ∉ s0.val := by simp
    simp only [hi_not, ↓reduceDIte]
    by_cases hij : i = j₀
    · rcases hij with rfl
      rw [koszulCoeffProj_congr (s₂ := t0) (by ext k; simp [t0]) z.val]
      change (ExteriorAlgebra.basisEraseSign i _ : ℤ) • ((MvPolynomial.X i : S) •
        koszulCoeffProj ℚ m _ 1 t0 (b.exteriorPower 1 t0 ⊗ₜ[S] yB)) = 0
      rw [koszulCoeffProj_basis_tmul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hmul : (MvPolynomial.X i : S) * squarefreeMonomial ℚ B = squarefreeMonomial ℚ A := by
        rw [squarefreeMonomial_eq_monomial_finsetExp, squarefreeMonomial_eq_monomial_finsetExp,
          X, monomial_mul_monomial, one_mul]
        refine congrArg (monomial · (1 : ℚ)) ?_; ext k
        simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, finsetExp_apply, hB,
          Finset.mem_erase]
        by_cases hki : k = i
        · subst hki; simp [hA]
        · simp [hki, hA]
      have hXi : (MvPolynomial.X i : S) • yB = 0 := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        change MvPolynomial.X i * squarefreeMonomial ℚ B ∈ J; rw [hmul]; exact hAJ
      rw [hXi, smul_zero]
    · have hne : t0 ≠ Set.powersetCard.ofCard (s := insert i s0.val)
          (by rw [Finset.card_insert_of_notMem hi_not, s0.prop]) := fun heq ↦ by
        have hmem : j₀ ∈ (Set.powersetCard.ofCard (s := insert i s0.val)
            (by rw [Finset.card_insert_of_notMem hi_not, s0.prop])).val := heq ▸ by simp [t0]
        simp [Ne.symm hij] at hmem
      change (ExteriorAlgebra.basisEraseSign i _ : ℤ) • ((MvPolynomial.X i : S) •
        koszulCoeffProj ℚ m _ 1 _ (b.exteriorPower 1 t0 ⊗ₜ[S] yB)) = 0
      rw [koszulCoeffProj_basis_tmul, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        smul_zero, smul_zero]
  rw [hex] at hz_ker; obtain ⟨w, hw⟩ := hz_ker
  have _ := subsingleton_koszulModulePiece_idealFactor_of_squarefree_of_lt J hI hd
    (a := finsetExpInt A) (fun j ↦ ⟨finsetExpInt_nonneg A j, by
      rw [finsetExpInt_apply]; split_ifs <;> omega⟩) hm
  rw [Subsingleton.elim w 0, map_zero] at hw
  have hzt0 := congrArg (koszulCoeffProj ℚ m (idealFactor I J) 1 t0)
    (congrArg Subtype.val hw.symm)
  change koszulCoeffProj ℚ m (idealFactor I J) 1 t0 (b.exteriorPower 1 t0 ⊗ₜ[S] yB) = 0 at hzt0
  rw [koszulCoeffProj_basis_tmul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hzt0
  exact hyB_ne hzt0

/-- Positive and negative `ExactAt 1` multidegree witnesses for
`varZeroIdealFinTwo / prodIdealFinTwo` over `ℚ[X₀, X₁]`. -/
theorem exists_exactAt_and_not_exactAt_koszulMultigradedComplex_fin_two :
    (∃ a : Fin 2 →₀ ℤ,
      (koszulMultigradedComplex
        (idealFactorMultigradedPiece ℚ varZeroIdealFinTwo prodIdealFinTwo) a).ExactAt 1) ∧
    (∃ a : Fin 2 →₀ ℤ,
      ¬ (koszulMultigradedComplex
        (idealFactorMultigradedPiece ℚ varZeroIdealFinTwo prodIdealFinTwo) a).ExactAt 1) := by
  refine ⟨⟨Finsupp.single 0 2, exactAt_koszulMultigradedComplex_idealFactor_of_two_le
    isSquarefree_varZeroIdealFinTwo isSquarefree_prodIdealFinTwo ⟨0, by simp⟩ 0⟩,
    ⟨finsetExpInt ({0, 1} : Finset (Fin 2)), ?_⟩⟩
  refine not_exactAt_one_of_single_mem_fin isSquarefree_varZeroIdealFinTwo
    isGeneratedInDegreeGe_one_varZeroIdealFinTwo (by decide) (j₀ := 1) (A := {0, 1}) (B := {0})
    (by decide) (by decide) ?_ ?_ sing0_notMem_prodIdealFinTwo
  · rw [varZeroIdealFinTwo_def]; exact Ideal.subset_span ⟨{0}, rfl, rfl⟩
  · rw [prodIdealFinTwo_def]; exact Ideal.subset_span ⟨{0, 1}, rfl, rfl⟩

/-- Exact graded depth evaluation on `ℚ[X₀, X₁]`:
`mvPolyGradedDepth ℚ (Fin 2) (idealFactor varZeroIdealFinTwo prodIdealFinTwo) = 1`. -/
theorem mvPolyGradedDepth_fin_two_idealFactor_eq_one :
    mvPolyGradedDepth ℚ (Fin 2) (idealFactor varZeroIdealFinTwo prodIdealFinTwo) = 1 := by
  refine le_antisymm ?_
    (le_mvPolyGradedDepth_idealFactor isSquarefree_varZeroIdealFinTwo
      isSquarefree_prodIdealFinTwo isGeneratedInDegreeGe_one_varZeroIdealFinTwo)
  refine mvPolyGradedDepth_le_of_nontrivial_koszulHomology (j := 1) (by decide) ?_
  obtain ⟨a, ha⟩ := exists_exactAt_and_not_exactAt_koszulMultigradedComplex_fin_two.2
  let _ : DirectSum.Decomposition
      (idealFactorMultigradedPiece ℚ varZeroIdealFinTwo prodIdealFinTwo) :=
    idealFactorDecomposition isSquarefree_varZeroIdealFinTwo.isMonomialIdeal
      isSquarefree_prodIdealFinTwo.isMonomialIdeal
  exact nontrivial_koszulHomology_succ_of_not_exactAt
    (idealFactorMultigradedPiece ℚ varZeroIdealFinTwo prodIdealFinTwo) ha

/-- Exact graded depth evaluation on `ℚ[X₀, X₁, X₂]` for the path ideal factor
`pathIdealFinThree / topMonomialIdealFinThree`: `mvPolyGradedDepth = 2`. -/
theorem mvPolyGradedDepth_pathIdealFactor_fin_three :
    mvPolyGradedDepth ℚ (Fin 3)
      (idealFactor pathIdealFinThree topMonomialIdealFinThree) = 2 := by
  have hI : IsSquarefreeMonomialIdeal pathIdealFinThree :=
    pathIdealFinThree_def ▸ isSquarefreeMonomialIdeal_span_image _
  have hJ : IsSquarefreeMonomialIdeal topMonomialIdealFinThree :=
    topMonomialIdealFinThree_def ▸ isSquarefreeMonomialIdeal_span_image _
  have hd : IsGeneratedInDegreeGe pathIdealFinThree 2 :=
    (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
      ⟨{{0, 1}, {1, 2}}, by rintro A (rfl | rfl) <;> decide, pathIdealFinThree_def⟩).2
  have hd3 : IsGeneratedInDegreeGe topMonomialIdealFinThree 3 :=
    (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
      ⟨{{0, 1, 2}}, by rintro A rfl; decide, topMonomialIdealFinThree_def⟩).2
  refine le_antisymm ?_ (le_mvPolyGradedDepth_idealFactor hI hJ hd)
  refine mvPolyGradedDepth_le_of_nontrivial_koszulHomology (j := 2) (by decide) ?_
  let _ : DirectSum.Decomposition
      (idealFactorMultigradedPiece ℚ pathIdealFinThree topMonomialIdealFinThree) :=
    idealFactorDecomposition hI.isMonomialIdeal hJ.isMonomialIdeal
  refine nontrivial_koszulHomology_succ_of_not_exactAt (k := 0)
    (idealFactorMultigradedPiece ℚ pathIdealFinThree topMonomialIdealFinThree)
    (a := finsetExpInt ({0, 1, 2} : Finset (Fin 3))) ?_
  refine not_exactAt_one_of_single_mem_fin hI hd (by decide) (j₀ := 2) (A := {0, 1, 2})
    (B := {0, 1}) (by decide) (by decide) ?_ ?_ fun hmem ↦ by
    have hle := hJ.isGeneratedInDegreeGe_iff.mp hd3 {0, 1} hmem; revert hle; decide
  · rw [pathIdealFinThree_def]; exact Ideal.subset_span ⟨{0, 1}, Or.inl rfl, rfl⟩
  · rw [topMonomialIdealFinThree_def]; exact Ideal.subset_span ⟨{0, 1, 2}, rfl, rfl⟩

/-- Stanley's conjecture holds for `pathIdealFinThree / topMonomialIdealFinThree` over
`ℚ[X₀, X₁, X₂]`, with both `mvPolyGradedDepth` and `stanleyDepth` equal to `2`. -/
theorem satisfiesStanleyConjecture_pathIdealFactor_fin_three :
    SatisfiesStanleyConjecture
      (idealFactorMultigradedPiece ℚ pathIdealFinThree topMonomialIdealFinThree) := by
  rw [satisfiesStanleyConjecture_iff, mvPolyGradedDepth_pathIdealFactor_fin_three,
    stanleyDepth_pathIdealFactor_fin_three]

end Witnesses

end MvPolynomial
