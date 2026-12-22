module

public import PaperLib.Probability.Copula.Multivariate.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Multivariate Copula Calculus, Marginals, Permutations, Bivariate Bridge, and Bounds

This module develops structural calculus and regularity properties for multivariate `d`-copulas:
degenerate hyperrectangle vanishing, permutation equivariance of `hyperrectVol`, lower-dimensional
marginal slices `marginalLast`, coordinate permutation order automorphisms `reindex`, the exact
order isomorphism `MultivariateCopula 2 ≃o Copula`, coordinatewise monotonicity, `[0, 1]` range,
`ℓ¹` `1`-Lipschitz continuity, joint continuity, and the universal multivariate Fréchet–Hoeffding
upper and lower inequalities together with `OrderTop (MultivariateCopula d)`.

## Main declarations

* `ProbabilityTheory.hyperrectVol_eq_zero_of_eq`, `ProbabilityTheory.hyperrectVol_reindex`,
  `ProbabilityTheory.hyperrectVol_two_eq`, `ProbabilityTheory.isMultivariateCopula_two_iff`:
  degenerate-box vanishing, permutation equivariance, and planar reduction.
* `ProbabilityTheory.MultivariateCopula.hyperrectVol_snoc_zero_one`,
  `ProbabilityTheory.MultivariateCopula.marginalLast`,
  `ProbabilityTheory.MultivariateCopula.perm`, `ProbabilityTheory.MultivariateCopula.reindex`,
  `ProbabilityTheory.MultivariateCopula.equivBivariate`: unit-face marginal reduction, marginal
  slices, coordinate permutation automorphisms, and bivariate order isomorphism.
* `ProbabilityTheory.MultivariateCopula.mono_update`, `ProbabilityTheory.MultivariateCopula.mono`,
  `ProbabilityTheory.MultivariateCopula.mem_Icc`,
  `ProbabilityTheory.MultivariateCopula.sub_update_le`,
  `ProbabilityTheory.MultivariateCopula.abs_sub_le`,
  `ProbabilityTheory.MultivariateCopula.continuous`: monotonicity, range, `ℓ¹` `1`-Lipschitz bound,
  and joint continuity.
* `ProbabilityTheory.MultivariateCopula.le_frechetUpper`,
  `ProbabilityTheory.MultivariateCopula.frechetLowerFun_le`,
  `ProbabilityTheory.MultivariateCopula.instOrderTop`,
  `ProbabilityTheory.MultivariateCopula.top_eq_frechetUpper`: universal multivariate
  Fréchet–Hoeffding bounds and top element.
-/

public section

noncomputable section

open Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Coordinate Reduction, Marginals, Permutations, and Bivariate Bridge -/

private lemma sum_finset_split {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G]
    (k : ι) (f : Finset ι → G) :
    ∑ S : Finset ι, f S = ∑ T ∈ (Finset.univ.erase k).powerset, (f T + f (insert k T)) := by
  conv_lhs =>
    rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ k),
      Finset.sum_powerset_insert (Finset.notMem_erase k _), ← Finset.sum_add_distrib]

/-- **Degenerate hyperrectangle vanishing**: if `a k = b k` for some coordinate `k`, then
`hyperrectVol C a b = 0` for every function `C`. -/
theorem hyperrectVol_eq_zero_of_eq {d : ℕ} (C : (Fin d → unitInterval) → ℝ)
    {a b : Fin d → unitInterval} {k : Fin d} (hk : a k = b k) :
    hyperrectVol C a b = 0 := by
  rw [hyperrectVol_def, sum_finset_split k]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have hkT := Finset.notMem_of_mem_powerset_of_notMem hT (Finset.notMem_erase k _)
  have hvert : boxVertex a b (insert k T) = boxVertex a b T := by
    ext i; rcases eq_or_ne i k with rfl | hik <;> simp [boxVertex_apply, *]
  rw [Finset.card_insert_of_notMem hkT, pow_succ, hvert]; ring

/-- Reindexing coordinates by a permutation `σ : Equiv.Perm (Fin d)` preserves `hyperrectVol`. -/
theorem hyperrectVol_reindex {d : ℕ} (σ : Equiv.Perm (Fin d)) (C : (Fin d → unitInterval) → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u ↦ C (u ∘ σ)) a b = hyperrectVol C (a ∘ σ) (b ∘ σ) := by
  rw [hyperrectVol_def, hyperrectVol_def]
  let e : Finset (Fin d) ≃ Finset (Fin d) :=
    { toFun S := S.map σ.toEmbedding
      invFun T := T.map σ.symm.toEmbedding
      left_inv S := by ext i; simp
      right_inv T := by ext i; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hcard : (e T).card = T.card := Finset.card_map _
  have hvert : (boxVertex a b (e T)) ∘ σ = boxVertex (a ∘ σ) (b ∘ σ) T := by
    funext i; simp [e, Function.comp_apply, boxVertex_apply]
  rw [hcard, hvert]

/-- Explicit planar expansion of `hyperrectVol` in dimension `d = 2`. -/
theorem hyperrectVol_two_eq (C : (Fin 2 → unitInterval) → ℝ) (a b : Fin 2 → unitInterval) :
    hyperrectVol C a b = C ![b 0, b 1] - C ![b 0, a 1] - C ![a 0, b 1] + C ![a 0, a 1] := by
  rw [hyperrectVol_def, sum_finset_split (0 : Fin 2)]
  have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have hpow : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
  rw [herase, hpow, Finset.sum_pair (by decide)]
  have hv (S : Finset (Fin 2)) : boxVertex a b S = ![boxVertex a b S 0, boxVertex a b S 1] := by
    ext i; fin_cases i <;> rfl
  have hins0 : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := rfl
  have hc3 : (insert (0 : Fin 2) ({1} : Finset (Fin 2))).card = 2 := by decide
  rw [hins0, Finset.card_empty, Finset.card_singleton, Finset.card_singleton, hc3,
    hv ∅, hv {0}, hv {1}, hv (insert 0 {1})]
  simp only [boxVertex_apply, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton,
    Finset.mem_insert, Fin.isValue, one_ne_zero, zero_ne_one, or_false, or_true]
  ring

/-- A function `C : (Fin 2 → unitInterval) → ℝ` is a `2`-copula iff `(u, v) ↦ C ![u, v]` is a
bivariate copula (`IsCopula`). -/
theorem isMultivariateCopula_two_iff {C : (Fin 2 → unitInterval) → ℝ} :
    IsMultivariateCopula 2 C ↔ IsCopula (fun u v ↦ C ![u, v]) := by
  rw [isMultivariateCopula_iff, isCopula_iff]
  have hpair (u : Fin 2 → unitInterval) : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
  have hupd0 (t : unitInterval) : Function.update (1 : Fin 2 → unitInterval) 0 t = ![t, 1] := by
    ext i; fin_cases i <;> simp
  have hupd1 (t : unitInterval) : Function.update (1 : Fin 2 → unitInterval) 1 t = ![1, t] := by
    ext i; fin_cases i <;> simp
  refine ⟨fun ⟨h0, h1, hvol⟩ ↦ ⟨fun u ↦ h0 ![u, 0] ⟨1, rfl⟩, fun v ↦ h0 ![0, v] ⟨0, rfl⟩,
    fun u ↦ by simpa [hupd0] using h1 0 u, fun v ↦ by simpa [hupd1] using h1 1 v,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩, fun ⟨hzr, hzl, hor, hol, hrect⟩ ↦ ⟨fun u ⟨i, hi⟩ ↦ ?_,
    fun i t ↦ ?_, fun a b hab ↦ ?_⟩⟩
  · have hv' := hvol (a := ![u₁, v₁]) (b := ![u₂, v₂]) fun i ↦ by fin_cases i <;> assumption
    simpa [hyperrectVol_two_eq] using hv'
  · rw [← hpair u]; fin_cases i
    · change u 0 = 0 at hi; rw [hi]; exact hzl (u 1)
    · change u 1 = 0 at hi; rw [hi]; exact hzr (u 0)
  · fin_cases i
    · change C (Function.update 1 0 t) = t; rw [hupd0]; exact hor t
    · change C (Function.update 1 1 t) = t; rw [hupd1]; exact hol t
  · rw [hyperrectVol_two_eq]; exact hrect (hab 0) (hab 1)

namespace MultivariateCopula

/-- **Unit-face marginal volume reduction**: fixing the last coordinate interval of an
`(m + 1)`-copula `C` to `[0, 1]` reduces the `(m + 1)`-dimensional volume to the `m`-dimensional
volume of the marginal slice `u ↦ C (Fin.snoc u 1)`. -/
theorem hyperrectVol_snoc_zero_one {m : ℕ} (C : MultivariateCopula (m + 1))
    (a b : Fin m → unitInterval) :
    hyperrectVol C (Fin.snoc a 0) (Fin.snoc b 1) =
      hyperrectVol (fun u ↦ C (Fin.snoc u 1)) a b := by
  rw [hyperrectVol_def, sum_finset_split (Fin.last m), hyperrectVol_def]
  have hsimp : ∑ T ∈ (Finset.univ.erase (Fin.last m)).powerset,
      ((-1 : ℝ) ^ T.card * C (boxVertex (Fin.snoc a 0) (Fin.snoc b 1) T) +
        (-1 : ℝ) ^ (insert (Fin.last m) T).card *
          C (boxVertex (Fin.snoc a 0) (Fin.snoc b 1) (insert (Fin.last m) T))) =
      ∑ T ∈ (Finset.univ.erase (Fin.last m)).powerset,
        (-1 : ℝ) ^ T.card * C (boxVertex (Fin.snoc a 0) (Fin.snoc b 1) T) :=
    Finset.sum_congr rfl fun T _ ↦ by
      have hz : C (boxVertex (Fin.snoc a 0) (Fin.snoc b 1) (insert (Fin.last m) T)) = 0 :=
        C.map_eq_zero_of_apply_eq_zero (i := Fin.last m) (by simp [boxVertex_apply])
      rw [hz, mul_zero, add_zero]
  rw [hsimp]
  let emb : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
  have himg : (Finset.univ : Finset (Fin m)).map emb = Finset.univ.erase (Fin.last m) := by
    ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, emb,
      Fin.castSuccEmb_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ Fin.castSucc_ne_last j, trivial⟩,
      fun ⟨hne, _⟩ ↦ ⟨i.castPred hne, Fin.castSucc_castPred i hne⟩⟩
  rw [← himg]
  refine (Finset.sum_nbij (fun S : Finset (Fin m) ↦ S.map emb)
    (fun S _ ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ S)))
    (fun _ _ _ _ hEq ↦ Finset.map_injective emb hEq) ?_ ?_).symm
  · intro T hT
    have hT' := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
    refine ⟨T.preimage emb emb.injective.injOn, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext i; simp only [Finset.mem_map, Finset.mem_preimage, emb]
    refine ⟨fun ⟨j, hj, hij⟩ ↦ hij ▸ hj, fun hiT ↦ ?_⟩
    rcases Finset.mem_map.mp (hT' hiT) with ⟨j, _, rfl⟩
    exact ⟨j, hiT, rfl⟩
  · intro S _
    have hvert : boxVertex (Fin.snoc a 0) (Fin.snoc b 1) (S.map emb) =
        Fin.snoc (boxVertex a b S) 1 := by
      funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [boxVertex_apply, emb, Fin.castSucc_ne_last]
      · simp [emb, boxVertex_apply]
    rw [Finset.card_map, hvert]

/-- Lower-dimensional **marginal slice** `C.marginalLast : MultivariateCopula m` obtained from an
`(m + 1)`-copula `C` by setting the last coordinate equal to `1`. -/
def marginalLast {m : ℕ} (C : MultivariateCopula (m + 1)) : MultivariateCopula m where
  toFun u := C (Fin.snoc u 1)
  grounded' := fun u ⟨i, hi⟩ ↦ C.map_eq_zero_of_apply_eq_zero (i := i.castSucc) (by simp [hi])
  uniform_margin' i t := by
    have hsnoc : Fin.snoc (Function.update (1 : Fin m → unitInterval) i t) 1 =
        Function.update (1 : Fin (m + 1) → unitInterval) i.castSucc t := by
      ext j; refine Fin.lastCases (by simp [(Fin.castSucc_ne_last i).symm])
        (fun k ↦ by rcases eq_or_ne k i with rfl | hki <;> simp [*]) j
    rw [hsnoc, C.uniform_margin]
  hyperrectVol_nonneg' a b hab := by
    rw [← C.hyperrectVol_snoc_zero_one a b]
    exact C.hyperrectVol_nonneg fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simpa using hab j) i

/-- Pointwise evaluation of `MultivariateCopula.marginalLast`. -/
@[simp, grind =]
theorem marginalLast_apply {m : ℕ} (C : MultivariateCopula (m + 1)) (u : Fin m → unitInterval) :
    C.marginalLast u = C (Fin.snoc u 1) := by
  rw [← toFun_eq_coe]; rfl

/-- The last-coordinate marginal of `indep (m + 1)` is `indep m`. -/
@[simp]
theorem marginalLast_indep (m : ℕ) : (indep (m + 1)).marginalLast = indep m := by
  ext u; simp [Fin.prod_univ_castSucc]

/-- The last-coordinate marginal of `frechetUpper (m + 1)` is `frechetUpper m` (`m ≥ 1`). -/
@[simp]
theorem marginalLast_frechetUpper (m : ℕ) [NeZero m] :
    (frechetUpper (m + 1)).marginalLast = frechetUpper m := by
  ext u; simp only [marginalLast_apply, frechetUpper_apply]
  refine le_antisymm
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_)
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_)
  · let v : Fin (m + 1) → unitInterval := Fin.snoc u 1
    have hv : (v i.castSucc : ℝ) = u i := by simp [v]
    rw [← hv]
    exact Finset.inf'_le (fun j : Fin (m + 1) ↦ (v j : ℝ)) (Finset.mem_univ i.castSucc)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, Set.Icc.coe_one]
      exact (Finset.inf'_le (fun k : Fin m ↦ (u k : ℝ))
        (Finset.mem_univ ⟨0, NeZero.pos m⟩)).trans (unitInterval.le_one _)
    · simp only [Fin.snoc_castSucc]
      exact Finset.inf'_le (fun k : Fin m ↦ (u k : ℝ)) (Finset.mem_univ i)

/-- Coordinate permutation action on `d`-copulas: `(C.perm σ) u = C (u ∘ σ)`. -/
def perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (C : MultivariateCopula d) : MultivariateCopula d where
  toFun u := C (u ∘ σ)
  grounded' := fun u ⟨i, hi⟩ ↦ C.map_eq_zero_of_apply_eq_zero (i := σ.symm i) (by simp [hi])
  uniform_margin' i t := by
    have hupd : (Function.update (1 : Fin d → unitInterval) i t) ∘ σ =
        Function.update (1 : Fin d → unitInterval) (σ.symm i) t := by
      ext j; rcases eq_or_ne j (σ.symm i) with rfl | hj
      · simp
      · simp [hj, show σ j ≠ i from fun h ↦ hj (by simpa using congrArg σ.symm h)]
    rw [hupd, C.uniform_margin]
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_reindex]; exact C.hyperrectVol_nonneg fun i ↦ hab (σ i)

/-- Pointwise evaluation of `MultivariateCopula.perm`. -/
@[simp, grind =]
theorem perm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : C.perm σ u = C (u ∘ σ) := by
  rw [← toFun_eq_coe]; rfl

/-- The identity permutation acts trivially on `MultivariateCopula d`. -/
@[simp]
theorem perm_refl {d : ℕ} (C : MultivariateCopula d) : C.perm (Equiv.refl (Fin d)) = C := by
  ext u; simp

/-- Composition law for coordinate permutations on `MultivariateCopula d`. -/
@[simp]
theorem perm_trans {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (C : MultivariateCopula d) :
    (C.perm σ).perm τ = C.perm (σ.trans τ) := by ext u; simp [Function.comp_def]

/-- Coordinate permutation induces an order automorphism
`MultivariateCopula d ≃o MultivariateCopula d`. -/
def reindex {d : ℕ} (σ : Equiv.Perm (Fin d)) : MultivariateCopula d ≃o MultivariateCopula d where
  toFun := perm σ
  invFun := perm σ.symm
  left_inv C := by ext u; simp
  right_inv C := by ext u; simp
  map_rel_iff' := by
    intro C₁ C₂; simp only [Equiv.coe_fn_mk, le_def, perm_apply]
    exact ⟨fun h u ↦ by simpa [Function.comp_def] using h (u ∘ σ.symm), fun h u ↦ h (u ∘ σ)⟩

/-- Pointwise evaluation of `MultivariateCopula.reindex`. -/
@[simp, grind =]
theorem reindex_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : reindex σ C u = C (u ∘ σ) := perm_apply σ C u

/-- The inverse of `reindex σ` is `reindex σ.symm`. -/
@[simp]
theorem reindex_symm {d : ℕ} (σ : Equiv.Perm (Fin d)) : (reindex σ).symm = reindex σ.symm := by
  ext C; rfl

/-- Reindexing by the identity permutation is `OrderIso.refl`. -/
@[simp]
theorem reindex_refl {d : ℕ} : reindex (Equiv.refl (Fin d)) = OrderIso.refl _ := by
  ext C u; simp

/-- Exact order isomorphism `MultivariateCopula 2 ≃o Copula` identifying `2`-copulas with bivariate
copulas. -/
def equivBivariate : MultivariateCopula 2 ≃o Copula where
  toFun C := Copula.ofIsCopula (fun u v ↦ C ![u, v])
    (isMultivariateCopula_two_iff.mp C.isMultivariateCopula)
  invFun C := ofIsMultivariateCopula (fun u ↦ C (u 0) (u 1))
    (isMultivariateCopula_two_iff.mpr C.isCopula)
  left_inv C := by ext u; simp [show ![u 0, u 1] = u by ext i; fin_cases i <;> rfl]
  right_inv C := by ext u v; simp
  map_rel_iff' := by
    intro C₁ C₂; simp only [Equiv.coe_fn_mk, Copula.le_def, Copula.ofIsCopula_apply, le_def]
    exact ⟨fun h u ↦ by rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl]; exact h _ _,
      fun h u v ↦ h ![u, v]⟩

/-- Pointwise evaluation of `MultivariateCopula.equivBivariate`. -/
@[simp, grind =]
theorem equivBivariate_apply (C : MultivariateCopula 2) (u v : unitInterval) :
    equivBivariate C u v = C ![u, v] := by
  change Copula.ofIsCopula (fun u v ↦ C ![u, v]) _ u v = C ![u, v]; simp

/-- Pointwise evaluation of `MultivariateCopula.equivBivariate.symm`. -/
@[simp, grind =]
theorem equivBivariate_symm_apply (C : Copula) (u : Fin 2 → unitInterval) :
    equivBivariate.symm C u = C (u 0) (u 1) := by
  change ofIsMultivariateCopula (fun u ↦ C (u 0) (u 1)) _ u = C (u 0) (u 1); simp

/-- `equivBivariate` maps `MultivariateCopula.indep 2` to `Copula.indep`. -/
@[simp]
theorem equivBivariate_indep : equivBivariate (indep 2) = Copula.indep := by
  ext u v; simp [Fin.prod_univ_two]

/-- `equivBivariate` maps `MultivariateCopula.frechetUpper 2` to `Copula.frechetUpper`. -/
@[simp]
theorem equivBivariate_frechetUpper : equivBivariate (frechetUpper 2) = Copula.frechetUpper := by
  ext u v; simp only [equivBivariate_apply, frechetUpper_apply, Copula.frechetUpper_apply]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

/-! ### 2. Monotonicity, `ℓ¹` Lipschitz Regularity, and Universal Fréchet–Hoeffding Bounds -/

/-- Single-coordinate monotonicity of a `d`-copula: for `t₁ ≤ t₂`, updating coordinate `k` from
`t₁` to `t₂` does not decrease `C`. -/
theorem mono_update {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) (k : Fin d)
    {t₁ t₂ : unitInterval} (ht : t₁ ≤ t₂) :
    C (Function.update u k t₁) ≤ C (Function.update u k t₂) := by
  let a : Fin d → unitInterval := Function.update 0 k t₁
  let b : Fin d → unitInterval := Function.update u k t₂
  have hab : a ≤ b := fun i ↦ by rcases eq_or_ne i k with rfl | hik <;> simp [a, b, *]
  have hvol := C.hyperrectVol_nonneg hab
  rw [hyperrectVol_def, sum_finset_split k] at hvol
  have hsum : ∑ T ∈ (Finset.univ.erase k).powerset,
      ((-1 : ℝ) ^ T.card * C (boxVertex a b T) +
        (-1 : ℝ) ^ (insert k T).card * C (boxVertex a b (insert k T))) =
      C (Function.update u k t₂) - C (Function.update u k t₁) := by
    rw [Finset.sum_eq_single ∅]
    · have hv1 : boxVertex a b (insert k ∅) = Function.update u k t₁ := by
        ext i; rcases eq_or_ne i k with rfl | hik <;> simp [boxVertex_apply, a, b, *]
      rw [Finset.card_empty, show (insert k (∅ : Finset (Fin d))).card = 1 from rfl,
        boxVertex_empty, hv1]; simp only [b]; ring
    · intro T hT hne
      obtain ⟨j, hjT⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hjk := Finset.ne_of_mem_erase (Finset.mem_powerset.mp hT hjT)
      rw [C.map_eq_zero_of_apply_eq_zero (i := j) (by simp [boxVertex_apply, hjT, a, hjk]),
        C.map_eq_zero_of_apply_eq_zero (i := j) (by simp [boxVertex_apply, hjT, a, hjk])]; ring
    · exact fun hnot ↦ (hnot (Finset.empty_mem_powerset _)).elim
  linarith

private def prefixInterp {d : ℕ} (u v : Fin d → unitInterval) (n : ℕ) : Fin d → unitInterval :=
  fun i ↦ if i.val < n then v i else u i

private lemma prefixInterp_zero {d : ℕ} (u v : Fin d → unitInterval) : prefixInterp u v 0 = u := by
  ext i; simp [prefixInterp]

private lemma prefixInterp_self {d : ℕ} (u v : Fin d → unitInterval) : prefixInterp u v d = v := by
  ext i; simp [prefixInterp, i.isLt]

private lemma prefixInterp_succ {d : ℕ} (u v : Fin d → unitInterval) {k : ℕ} (hk : k < d) :
    prefixInterp u v (k + 1) = Function.update (prefixInterp u v k) ⟨k, hk⟩ (v ⟨k, hk⟩) := by
  ext i; rcases eq_or_ne i ⟨k, hk⟩ with rfl | hne
  · simp [prefixInterp]
  · have hval : i.val ≠ k := fun h ↦ hne (Fin.ext h)
    simp [prefixInterp, hne, show (i.val < k + 1 ↔ i.val < k) by omega]

private lemma prefixInterp_eq_update_self {d : ℕ} (u v : Fin d → unitInterval) {k : ℕ}
    (hk : k < d) :
    prefixInterp u v k = Function.update (prefixInterp u v k) ⟨k, hk⟩ (u ⟨k, hk⟩) := by
  ext i; rcases eq_or_ne i ⟨k, hk⟩ with rfl | hne <;> simp [prefixInterp, *]

/-- **Joint coordinatewise monotonicity** of a `d`-copula: `u ≤ v → C u ≤ C v`. -/
theorem mono {d : ℕ} (C : MultivariateCopula d) {u v : Fin d → unitInterval} (huv : u ≤ v) :
    C u ≤ C v := by
  have hstep : ∀ n, n ≤ d → C u ≤ C (prefixInterp u v n) := fun n ↦ by
    induction n with
    | zero => intro _; rw [prefixInterp_zero]
    | succ k ih =>
      intro hk
      rw [prefixInterp_succ u v hk]
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      conv_lhs => rw [prefixInterp_eq_update_self u v hk]
      exact C.mono_update (prefixInterp u v k) ⟨k, hk⟩ (huv ⟨k, hk⟩)
  simpa [prefixInterp_self] using hstep d le_rfl

/-- Every `d`-copula (`[NeZero d]`) is nonnegative on `[0, 1]ᵈ`. -/
theorem nonneg {d : ℕ} [NeZero d] (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    0 ≤ C u := by
  have h0 : (0 : Fin d → unitInterval) ≤ u := fun i ↦ unitInterval.nonneg' (t := u i)
  simpa only [C.map_zero] using C.mono h0

/-- Upper bound `C u ≤ u i` for every coordinate `i : Fin d`. -/
theorem le_apply {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) (i : Fin d) :
    C u ≤ u i := by
  have hle : u ≤ Function.update (1 : Fin d → unitInterval) i (u i) := fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp only [Function.update_of_ne hji, Pi.one_apply]; exact unitInterval.le_one' (t := u j)
  simpa only [C.uniform_margin i (u i)] using C.mono hle

/-- Every `d`-copula (`[NeZero d]`) is bounded above by `1`. -/
theorem le_one {d : ℕ} [NeZero d] (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C u ≤ 1 :=
  (C.le_apply u ⟨0, NeZero.pos d⟩).trans (unitInterval.le_one _)

/-- Every `d`-copula (`[NeZero d]`) maps `Fin d → unitInterval` into `Set.Icc 0 1`. -/
theorem mem_Icc {d : ℕ} [NeZero d] (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C u ∈ Set.Icc 0 1 :=
  ⟨C.nonneg u, C.le_one u⟩

/-- Raising a distinct coordinate `j ≠ k` to `1` cannot decrease a `k`-coordinate increment. -/
private lemma sub_update_le_update_one {d : ℕ} (C : MultivariateCopula d)
    (z : Fin d → unitInterval) {k j : Fin d} (hjk : j ≠ k) {t₁ t₂ : unitInterval} (ht : t₁ ≤ t₂) :
    C (Function.update z k t₂) - C (Function.update z k t₁) ≤
      C (Function.update (Function.update z j 1) k t₂) -
        C (Function.update (Function.update z j 1) k t₁) := by
  let a : Fin d → unitInterval := Function.update (Function.update 0 k t₁) j (z j)
  let b : Fin d → unitInterval := Function.update (Function.update z j 1) k t₂
  have hab : a ≤ b := fun i ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp only [a, b, Function.update_self, Function.update_of_ne hjk]
      exact unitInterval.le_one' (t := z i)
    · rcases eq_or_ne i k with rfl | hik <;> simp [a, b, hjk.symm, *]
  have hvol := C.hyperrectVol_nonneg hab
  let E := Finset.univ.erase k
  have hE : E = insert j (E.erase j) :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)).symm
  rw [hyperrectVol_def, sum_finset_split k] at hvol
  change 0 ≤ ∑ T ∈ E.powerset, _ at hvol
  rw [hE, Finset.sum_powerset_insert (Finset.notMem_erase j _), ← Finset.sum_add_distrib] at hvol
  have hvanish : ∀ U ∈ (E.erase j).powerset, U ≠ ∅ → ∀ S : Finset (Fin d), U ⊆ S →
      C (boxVertex a b S) = 0 := fun U hU hne S hUS ↦ by
    obtain ⟨m, hmU⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hm_ej := Finset.mem_powerset.mp hU hmU
    exact C.map_eq_zero_of_apply_eq_zero (i := m) (by
      simp [boxVertex_apply, hUS hmU, a, Finset.ne_of_mem_erase hm_ej,
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm_ej)])
  have hsum : ∑ U ∈ (E.erase j).powerset,
      (((-1 : ℝ) ^ U.card * C (boxVertex a b U) +
          (-1 : ℝ) ^ (insert k U).card * C (boxVertex a b (insert k U))) +
        ((-1 : ℝ) ^ (insert j U).card * C (boxVertex a b (insert j U)) +
          (-1 : ℝ) ^ (insert k (insert j U)).card *
            C (boxVertex a b (insert k (insert j U))))) =
      (C (Function.update (Function.update z j 1) k t₂) -
          C (Function.update (Function.update z j 1) k t₁)) -
        (C (Function.update z k t₂) - C (Function.update z k t₁)) := by
    rw [Finset.sum_eq_single ∅]
    · have hv10 : boxVertex a b (insert k ∅) = Function.update (Function.update z j 1) k t₁ := by
        ext i; rcases eq_or_ne i k with rfl | hik <;> simp [boxVertex_apply, a, b, hjk.symm, *]
      have hv01 : boxVertex a b (insert j ∅) = Function.update z k t₂ := by
        ext i; rcases eq_or_ne i j with rfl | hij
        · simp [boxVertex_apply, a, hjk]
        · rcases eq_or_ne i k with rfl | hik <;> simp [boxVertex_apply, b, *]
      have hv11 : boxVertex a b (insert k (insert j ∅)) = Function.update z k t₁ := by
        ext i; rcases eq_or_ne i k with rfl | hik
        · simp [boxVertex_apply, a, hjk.symm]
        · rcases eq_or_ne i j with rfl | hij <;> simp [boxVertex_apply, a, b, *]
      have hc11 : (insert k (insert j (∅ : Finset (Fin d)))).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hjk.symm])]; rfl
      rw [Finset.card_empty, show (insert k (∅ : Finset (Fin d))).card = 1 from rfl,
        show (insert j (∅ : Finset (Fin d))).card = 1 from rfl, hc11,
        boxVertex_empty, hv10, hv01, hv11]; simp only [b]; ring
    · intro U hU hne
      rw [hvanish U hU hne U Subset.rfl,
        hvanish U hU hne (insert k U) (Finset.subset_insert k U),
        hvanish U hU hne (insert j U) (Finset.subset_insert j U),
        hvanish U hU hne (insert k (insert j U))
          ((Finset.subset_insert j U).trans (Finset.subset_insert k _))]; ring
    · exact fun hnot ↦ (hnot (Finset.empty_mem_powerset _)).elim
  linarith

/-- **Single-coordinate `1`-Lipschitz increment bound**: for `t₁ ≤ t₂`,
`C (Function.update u k t₂) - C (Function.update u k t₁) ≤ t₂ - t₁`. -/
theorem sub_update_le {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) (k : Fin d)
    {t₁ t₂ : unitInterval} (ht : t₁ ≤ t₂) :
    C (Function.update u k t₂) - C (Function.update u k t₁) ≤ (t₂ : ℝ) - t₁ := by
  have hraise : ∀ (S : Finset (Fin d)) (z : Fin d → unitInterval), k ∉ S →
      (∀ i, i ∉ S → i ≠ k → z i = 1) →
      C (Function.update z k t₂) - C (Function.update z k t₁) ≤ (t₂ : ℝ) - t₁ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      intro z _ hz1
      have hupd (t : unitInterval) :
          Function.update z k t = Function.update (1 : Fin d → unitInterval) k t := by
        ext i; rcases eq_or_ne i k with rfl | hik
        · simp
        · simp [hik, hz1 i (Finset.notMem_empty i) hik]
      rw [hupd t₂, hupd t₁, C.uniform_margin, C.uniform_margin]
    | @insert j T hjT ih =>
      intro z hk_ins hz1
      have hjk : j ≠ k := fun h ↦ hk_ins (h ▸ Finset.mem_insert_self j T)
      refine (C.sub_update_le_update_one z hjk ht).trans
        (ih (Function.update z j 1) (fun h ↦ hk_ins (Finset.mem_insert_of_mem h)) ?_)
      intro i hiT hik; rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hz1 i (by simp [hij, hiT]) hik]
  exact hraise (Finset.univ.erase k) u (Finset.notMem_erase k _) fun i hi hik ↦
    (hi (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)).elim

/-- Single-coordinate `1`-Lipschitz bound in absolute value. -/
theorem abs_sub_update_le {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) (k : Fin d)
    (t₁ t₂ : unitInterval) :
    |C (Function.update u k t₂) - C (Function.update u k t₁)| ≤ |(t₂ : ℝ) - t₁| := by
  rcases le_total t₁ t₂ with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr (C.mono_update u k ht)),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr ht))]
    exact C.sub_update_le u k ht
  · rw [abs_sub_comm (C (Function.update u k t₂)), abs_sub_comm (t₂ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (C.mono_update u k ht)),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr ht))]
    exact C.sub_update_le u k ht

/-- **Multivariate `ℓ¹` `1`-Lipschitz continuity**: for every `d`-copula `C` and all
`u, v : Fin d → unitInterval`, `|C v - C u| ≤ ∑ i : Fin d, |(v i : ℝ) - u i|`. -/
theorem abs_sub_le {d : ℕ} (C : MultivariateCopula d) (u v : Fin d → unitInterval) :
    |C v - C u| ≤ ∑ i : Fin d, |(v i : ℝ) - u i| := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < d then |(v ⟨k, hk⟩ : ℝ) - u ⟨k, hk⟩| else 0
  have hstep : ∀ n, n ≤ d → |C (prefixInterp u v n) - C u| ≤ ∑ k ∈ Finset.range n, g k := fun n ↦ by
    induction n with
    | zero => intro _; simp [prefixInterp_zero]
    | succ m ih =>
      intro hm
      have hm_lt : m < d := hm
      have htri : |C (prefixInterp u v (m + 1)) - C u| ≤
          |C (prefixInterp u v m) - C u| +
            |C (prefixInterp u v (m + 1)) - C (prefixInterp u v m)| := by
        simpa [sub_add_sub_cancel'] using abs_add_le (C (prefixInterp u v m) - C u)
          (C (prefixInterp u v (m + 1)) - C (prefixInterp u v m))
      have hinc : |C (prefixInterp u v (m + 1)) - C (prefixInterp u v m)| ≤ g m := by
        have h1 := prefixInterp_succ u v hm_lt
        have h2 := prefixInterp_eq_update_self u v hm_lt
        have hb := C.abs_sub_update_le (prefixInterp u v m) ⟨m, hm_lt⟩ (u ⟨m, hm_lt⟩) (v ⟨m, hm_lt⟩)
        rw [← h1, ← h2] at hb; simpa [g, hm_lt] using hb
      rw [Finset.sum_range_succ]
      exact htri.trans (add_le_add (ih (Nat.le_of_succ_le hm)) hinc)
  have hd := hstep d le_rfl
  rw [prefixInterp_self, ← Fin.sum_univ_eq_sum_range g d] at hd
  exact hd.trans_eq (Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt])

/-- Every `d`-copula is jointly continuous on `Fin d → unitInterval`. -/
theorem continuous {d : ℕ} (C : MultivariateCopula d) : Continuous C := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact continuous_of_discreteTopology
  · refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    refine ⟨ε / d, div_pos hε hdpos, fun v hv ↦ ?_⟩
    rw [Real.dist_eq]
    calc |C v - C u|
        ≤ ∑ i : Fin d, |(v i : ℝ) - u i| := C.abs_sub_le u v
      _ < ∑ _i : Fin d, (ε / d) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩)
            fun i _ ↦ by
              have hi : dist (v i : ℝ) (u i : ℝ) < ε / d :=
                (dist_pi_lt_iff (div_pos hε hdpos)).mp hv i
              rwa [Real.dist_eq] at hi
      _ = ε := by simp [mul_div_cancel₀ ε hdpos.ne']

/-- **Multivariate Fréchet–Hoeffding upper bound**: for `d ≥ 1` (`[NeZero d]`),
`C u ≤ frechetUpper d u`. -/
theorem le_frechetUpper {d : ℕ} [NeZero d] (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C u ≤ frechetUpper d u := by
  rw [frechetUpper_apply]
  exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ C.le_apply u i

/-- **Multivariate Fréchet–Hoeffding lower bound**: for `d ≥ 1` (`[NeZero d]`),
`frechetLowerFun d u ≤ C u`. -/
theorem frechetLowerFun_le {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : frechetLowerFun d u ≤ C u := by
  rw [frechetLowerFun_def]
  refine max_le ?_ (C.nonneg u)
  have hlip := C.abs_sub_le u 1
  rw [C.map_one, abs_of_nonneg (sub_nonneg.mpr (C.le_one u))] at hlip
  have hrhs : (∑ i : Fin d, |((1 : Fin d → unitInterval) i : ℝ) - u i|) =
      (d : ℝ) - ∑ i : Fin d, (u i : ℝ) := by
    have hc : (∑ i : Fin d, |((1 : Fin d → unitInterval) i : ℝ) - u i|) =
        ∑ i : Fin d, (1 - (u i : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (unitInterval.one_sub_nonneg (u i))
    rw [hc, Finset.sum_sub_distrib]; simp
  linarith

/-- For `d ≥ 1` (`[NeZero d]`), `MultivariateCopula d` has top element `frechetUpper d`. -/
instance instOrderTop {d : ℕ} [NeZero d] : OrderTop (MultivariateCopula d) where
  top := frechetUpper d
  le_top C := le_def.mpr fun u ↦ C.le_frechetUpper u

/-- The top element `⊤` of `MultivariateCopula d` (`d ≥ 1`) is `frechetUpper d`. -/
@[simp]
theorem top_eq_frechetUpper {d : ℕ} [NeZero d] :
    (⊤ : MultivariateCopula d) = frechetUpper d := (rfl)

end MultivariateCopula

end ProbabilityTheory
