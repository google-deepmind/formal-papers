module

public import PaperLib.Optimization.Combinatorial.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Edmonds' Greedy Algorithm and the Rado–Edmonds Matroid Characterization

This module develops Edmonds' greedy algorithm on polymatroids and base polyhedra together with
combinatorial greedy selection on hereditary set families and the Rado–Edmonds matroid theorem:

* **Prefix chains and greedy vectors**: `chainPrefix`, `greedyVec`, prefix telescoping
  `sum_greedyVec_chainPrefix`, `isTightSet_greedyVec_chainPrefix`, and `chainPrefix_eq_of_gt`.
* **Edmonds' polymatroid greedy theorem**: feasibility in `extendedPolymatroid`, `basePolyhedron`,
  and `polymatroid`, summation by parts `sum_mul_eq_sum_sub_mul_chainPrefix`, and greedy optimality.
* **Combinatorial greedy selection and Rado–Edmonds**: `greedyChain`, `greedyFinset`, matroid
  optimality (including `Matroid.greedyFinsetOn`), `rado_edmonds_matroid_iff_greedy`, and witnesses.

## Main declarations

* `chainPrefix`, `chainPrefix_eq_of_gt`, `greedyVec`, `sum_greedyVec_chainPrefix`,
  `sum_greedyVec_univ`, `isTightSet_greedyVec_chainPrefix`, `exists_equiv_antitone`,
  `exists_equiv_monotone`, `sum_mul_eq_sum_sub_mul_chainPrefix`, `greedyVec_mem_basePolyhedron`,
  `IsPolymatroidFn.greedyVec_mem_polymatroid_and_basePolyhedron`, `edmonds_greedy_basePolyhedron`,
  `edmonds_greedy_extendedPolymatroid`, `IsPolymatroidFn.edmonds_greedy_polymatroid`.
* `greedyChain`, `greedyFinset`, `maximal_greedyFinset`,
  `Matroid.card_greedyChain_indep_eq_finsetRk`, `Matroid.isBase_greedyFinset`,
  `Matroid.sum_le_sum_greedyFinset_of_isBase`, `Matroid.sum_greedyFinset_le_sum_of_isBase`,
  `Matroid.sum_le_sum_greedyFinset_of_indep`, `Matroid.sum_le_sum_filter_pos_greedyFinset_of_indep`,
  `Matroid.greedyFinsetOn`, `Matroid.isBase_greedyFinsetOn`,
  `Matroid.sum_le_sum_greedyFinsetOn_of_isBase`, `Matroid.sum_greedyFinsetOn_le_sum_of_isBase`,
  `Matroid.sum_le_sum_greedyFinsetOn_of_indep`.
* `rado_edmonds_matroid_iff_greedy`, `rado_edmonds_tfae`,
  `exists_isPolymatroidFn_greedyVec_optimal_fin_two`, `nonMatroidFamilyFinThree`,
  `not_exists_matroid_nonMatroidFamilyFinThree`, `exists_hereditary_not_greedy_optimal_fin_three`.

## References

* Sophie Rehberg, *Pruned Inside-Out Polytopes, Combinatorial Reciprocity Theorems and
  Generalized Permutahedra*, arXiv:2103.09073 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

/-! ### Enumeration prefix chains and Edmonds' greedy vector -/

section ChainPrefix
variable {E : Type*} {n : ℕ}

/-- The `k`-th prefix `P_k^σ = {σ i | i < k}` of an enumeration `σ : Fin n ≃ E`. -/
def chainPrefix (σ : Fin n ≃ E) (k : Fin (n + 1)) : Finset E :=
  (Finset.univ.filter (fun i : Fin n ↦ i.val < k.val)).map σ.toEmbedding

/-- Definitional formula for `chainPrefix`. -/
theorem chainPrefix_def (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    chainPrefix σ k = (Finset.univ.filter (fun i : Fin n ↦ i.val < k.val)).map σ.toEmbedding := rfl

/-- Membership characterization for `chainPrefix σ k`. -/
@[simp, grind =] theorem mem_chainPrefix_iff {σ : Fin n ≃ E} {k : Fin (n + 1)} {e : E} :
    e ∈ chainPrefix σ k ↔ (σ.symm e).val < k.val := by
  simp only [chainPrefix_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  exact ⟨fun ⟨i, hi, he⟩ ↦ by subst he; simpa using hi, fun h ↦ ⟨σ.symm e, h, σ.apply_symm_apply e⟩⟩

/-- The `0`-th prefix of an enumeration is the empty set. -/
@[simp, grind =] theorem chainPrefix_zero (σ : Fin n ≃ E) : chainPrefix σ 0 = ∅ := by ext e; simp

private lemma subset_chainPrefix_last (σ : Fin n ≃ E) (S : Finset E) :
    S ⊆ chainPrefix σ (Fin.last n) := fun e _ ↦ by
  rw [mem_chainPrefix_iff, Fin.val_last]; exact (σ.symm e).isLt

/-- The final prefix `chainPrefix σ (Fin.last n)` equals `Finset.univ` on `[Fintype E]`. -/
@[simp, grind =] theorem chainPrefix_last [Fintype E] (σ : Fin n ≃ E) :
    chainPrefix σ (Fin.last n) = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun e ↦ subset_chainPrefix_last σ {e} (Finset.mem_singleton_self e)

/-- `σ i` does not belong to `chainPrefix σ i.castSucc`. -/
theorem notMem_chainPrefix_castSucc (σ : Fin n ≃ E) (i : Fin n) :
    σ i ∉ chainPrefix σ i.castSucc := by simp

/-- Stepwise insertion formula for `chainPrefix σ i.succ`. -/
@[simp] theorem chainPrefix_succ [DecidableEq E] (σ : Fin n ≃ E) (i : Fin n) :
    chainPrefix σ i.succ = insert (σ i) (chainPrefix σ i.castSucc) := by
  ext e; simp only [mem_chainPrefix_iff, Fin.val_succ, Finset.mem_insert, Fin.val_castSucc]
  refine ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr fun heq ↦ Or.inl ?_, fun h ↦ ?_⟩
  · rw [← σ.apply_symm_apply e, show σ.symm e = i from Fin.ext heq]
  · exact h.elim (fun he ↦ by subst he; simp) Nat.lt_succ_of_lt

/-- The `k`-th prefix `chainPrefix σ k` has cardinality `k.val`. -/
@[simp, grind =] theorem card_chainPrefix (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    (chainPrefix σ k).card = k.val := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [chainPrefix_succ, Finset.card_insert_of_notMem (notMem_chainPrefix_castSucc σ i), ih,
      Fin.val_succ, Fin.val_castSucc]

/-- `chainPrefix σ` is monotone in `k : Fin (n + 1)`. -/
theorem chainPrefix_mono (σ : Fin n ≃ E) : Monotone (chainPrefix σ) := fun _ _ hjk _ he ↦
  mem_chainPrefix_iff.mpr ((mem_chainPrefix_iff.mp he).trans_le (Fin.le_iff_val_le_val.mp hjk))

/-- `chainPrefix σ` is strictly monotone in `k : Fin (n + 1)`. -/
theorem chainPrefix_strictMono (σ : Fin n ≃ E) : StrictMono (chainPrefix σ) := fun _ _ hjk ↦
  Finset.ssubset_iff_subset_ne.mpr ⟨chainPrefix_mono σ hjk.le, fun h ↦
    (Fin.lt_def.mp hjk).ne (by simpa using congrArg Finset.card h)⟩

/-- If `σ` orders `w` nonincreasingly and `w` is strictly larger on `S` than outside `S`, then `S`
equals `chainPrefix σ ⟨S.card, hk⟩`. -/
theorem chainPrefix_eq_of_gt {α : Type*} [LinearOrder α] (σ : Fin n ≃ E) (w : E → α)
    (hw : Antitone (w ∘ σ)) (S : Finset E) (hS : ∀ x ∈ S, ∀ y ∉ S, w y < w x) :
    ∃ hk : S.card < n + 1, chainPrefix σ ⟨S.card, hk⟩ = S := by
  classical
  have hk : S.card < n + 1 := Nat.lt_succ_of_le
    ((Finset.card_le_card (subset_chainPrefix_last σ S)).trans_eq (by simp))
  have hPcard : (chainPrefix σ ⟨S.card, hk⟩).card = S.card := card_chainPrefix σ ⟨S.card, hk⟩
  refine ⟨hk, (Finset.eq_of_subset_of_card_le (fun x hxS ↦ ?_) hPcard.le).symm⟩
  by_contra hxP
  obtain ⟨y, hyP, hyS⟩ := Finset.not_subset.mp fun hPS ↦
    hxP ((Finset.eq_of_subset_of_card_le hPS hPcard.symm.le).symm ▸ hxS)
  have hx_ge : S.card ≤ (σ.symm x).val :=
    Nat.le_of_not_lt fun hlt ↦ hxP (mem_chainPrefix_iff.mpr hlt)
  have hle := hw (Fin.le_iff_val_le_val.mpr ((mem_chainPrefix_iff.mp hyP).le.trans hx_ge))
  rw [Function.comp_apply, Function.comp_apply, σ.apply_symm_apply, σ.apply_symm_apply] at hle
  exact (hS x hxS y hyS).not_ge hle
end ChainPrefix

section GreedyVec
variable {E K : Type*} [DecidableEq E] {n : ℕ}

/-- Edmonds' greedy vector associated with `f : Finset E → K` and `σ : Fin n ≃ E`. -/
def greedyVec [Sub K] (f : Finset E → K) (σ : Fin n ≃ E) (e : E) : K :=
  marginalReturn f e (chainPrefix σ (σ.symm e).castSucc)

/-- Definitional formula for `greedyVec`. -/
theorem greedyVec_def [Sub K] (f : Finset E → K) (σ : Fin n ≃ E) :
    greedyVec f σ = fun e ↦ marginalReturn f e (chainPrefix σ (σ.symm e).castSucc) := rfl

/-- Pointwise evaluation of `greedyVec`. -/
@[grind =] theorem greedyVec_apply [Sub K] (f : Finset E → K) (σ : Fin n ≃ E) (e : E) :
    greedyVec f σ e = marginalReturn f e (chainPrefix σ (σ.symm e).castSucc) := rfl

/-- Along `σ`, `greedyVec f σ (σ i)` equals `marginalReturn f (σ i) (chainPrefix σ i.castSucc)`. -/
theorem greedyVec_sigma_eq_marginalReturn [Sub K] (f : Finset E → K) (σ : Fin n ≃ E) (i : Fin n) :
    greedyVec f σ (σ i) = marginalReturn f (σ i) (chainPrefix σ i.castSucc) := by
  rw [greedyVec_apply, Equiv.symm_apply_apply]

/-- Along `σ`, `greedyVec f σ (σ i)` is the prefix increment
`f (chainPrefix σ i.succ) - f (chainPrefix σ i.castSucc)`. -/
@[simp, grind =] theorem greedyVec_sigma [Sub K] (f : Finset E → K) (σ : Fin n ≃ E) (i : Fin n) :
    greedyVec f σ (σ i) = f (chainPrefix σ i.succ) - f (chainPrefix σ i.castSucc) := by
  rw [greedyVec_sigma_eq_marginalReturn, marginalReturn_def, chainPrefix_succ]

/-- `greedyVec` distributes over pointwise addition of set functions. -/
@[simp] theorem greedyVec_add [AddCommGroup K] (f g : Finset E → K) (σ : Fin n ≃ E) (e : E) :
    greedyVec (fun S ↦ f S + g S) σ e = greedyVec f σ e + greedyVec g σ e :=
  marginalReturn_add f g e _

/-- `greedyVec` distributes over pointwise subtraction of set functions. -/
@[simp] theorem greedyVec_sub [AddCommGroup K] (f g : Finset E → K) (σ : Fin n ≃ E) (e : E) :
    greedyVec (fun S ↦ f S - g S) σ e = greedyVec f σ e - greedyVec g σ e :=
  marginalReturn_sub f g e _

/-- The greedy vector of a constant set function is identically zero. -/
@[simp] theorem greedyVec_const [AddCommGroup K] (c : K) (σ : Fin n ≃ E) (e : E) :
    greedyVec (fun _ : Finset E ↦ c) σ e = 0 := marginalReturn_const c e _

/-- Shifting a set function `f` by an additive constant leaves `greedyVec f σ` unchanged. -/
theorem greedyVec_sub_const [AddCommGroup K] (f : Finset E → K) (c : K) (σ : Fin n ≃ E) :
    greedyVec (fun S ↦ f S - c) σ = greedyVec f σ := by ext e; simp

/-- **Prefix telescoping**: `∑ e ∈ chainPrefix σ k, greedyVec f σ e = f (chainPrefix σ k) - f ∅`. -/
theorem sum_greedyVec_chainPrefix [AddCommGroup K] (f : Finset E → K) (σ : Fin n ≃ E)
    (k : Fin (n + 1)) : ∑ e ∈ chainPrefix σ k, greedyVec f σ e = f (chainPrefix σ k) - f ∅ := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i), ih, greedyVec_sigma,
      chainPrefix_succ, sub_add_sub_cancel]

/-- When `f ∅ = 0`, summing `greedyVec f σ` over `chainPrefix σ k` equals `f (chainPrefix σ k)`. -/
theorem sum_greedyVec_chainPrefix_of_map_empty [AddCommGroup K] {f : Finset E → K} (h0 : f ∅ = 0)
    (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    ∑ e ∈ chainPrefix σ k, greedyVec f σ e = f (chainPrefix σ k) := by
  rw [sum_greedyVec_chainPrefix, h0, sub_zero]

/-- When `f ∅ = 0`, every prefix `chainPrefix σ k` is tight for `greedyVec f σ`. -/
theorem isTightSet_greedyVec_chainPrefix [AddCommGroup K] {f : Finset E → K} (h0 : f ∅ = 0)
    (σ : Fin n ≃ E) (k : Fin (n + 1)) : IsTightSet f (greedyVec f σ) (chainPrefix σ k) :=
  isTightSet_iff.mpr (sum_greedyVec_chainPrefix_of_map_empty h0 σ k)

/-- Summing `greedyVec f σ` over `E` yields `f Finset.univ - f ∅`. -/
theorem sum_greedyVec_univ [Fintype E] [AddCommGroup K] (f : Finset E → K) (σ : Fin n ≃ E) :
    ∑ e : E, greedyVec f σ e = f Finset.univ - f ∅ := by
  rw [← chainPrefix_last σ, sum_greedyVec_chainPrefix]

/-- When `f ∅ = 0`, summing `greedyVec f σ` over `E` equals `f Finset.univ`. -/
theorem sum_greedyVec_univ_of_map_empty [Fintype E] [AddCommGroup K] {f : Finset E → K}
    (h0 : f ∅ = 0) (σ : Fin n ≃ E) : ∑ e : E, greedyVec f σ e = f Finset.univ := by
  rw [sum_greedyVec_univ, h0, sub_zero]
end GreedyVec

/-! ### Edmonds' polymatroid greedy theorem -/

section EdmondsFeasibility
variable {E K : Type*} [DecidableEq E] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
  {n : ℕ}

/-- Monotonicity of `f` implies coordinatewise nonnegativity of `greedyVec f σ`. -/
theorem greedyVec_nonneg_of_monotone {f : Finset E → K} (hmono : Monotone f) (σ : Fin n ≃ E)
    (e : E) : 0 ≤ greedyVec f σ e :=
  hmono.marginalReturn_nonneg e (chainPrefix σ (σ.symm e).castSucc)

/-- **Edmonds' Greedy Feasibility (`EP(f)`)**: normalized submodular `f` gives
`greedyVec f σ ∈ extendedPolymatroid f`. -/
theorem greedyVec_mem_extendedPolymatroid {f : Finset E → K} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (σ : Fin n ≃ E) : greedyVec f σ ∈ extendedPolymatroid f := by
  rw [mem_extendedPolymatroid_iff]; intro S
  have hpref : ∀ k : Fin (n + 1),
      ∑ e ∈ S ∩ chainPrefix σ k, greedyVec f σ e ≤ f (S ∩ chainPrefix σ k) := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp [h0]
    | succ i ih =>
      rw [chainPrefix_succ]
      by_cases hi : σ i ∈ S
      · have hnot : σ i ∉ S ∩ chainPrefix σ i.castSucc :=
          fun h ↦ notMem_chainPrefix_castSucc σ i (Finset.mem_inter.mp h).2
        have hdim : greedyVec f σ (σ i) ≤
            f (insert (σ i) (S ∩ chainPrefix σ i.castSucc)) - f (S ∩ chainPrefix σ i.castSucc) := by
          rw [greedyVec_sigma_eq_marginalReturn, ← marginalReturn_def]
          exact hf.marginalReturn_le_of_subset Finset.inter_subset_right
            (notMem_chainPrefix_castSucc σ i)
        rw [Finset.inter_insert_of_mem hi, Finset.sum_insert hnot]
        exact (add_le_add hdim ih).trans_eq (sub_add_cancel _ _)
      · rwa [Finset.inter_insert_of_notMem hi]
  simpa only [Finset.inter_eq_left.mpr (subset_chainPrefix_last σ S)] using hpref (Fin.last n)

/-- **Edmonds' Greedy Feasibility (`B(f)`)**: normalized submodular `f` on `[Fintype E]` gives
`greedyVec f σ ∈ basePolyhedron f`. -/
theorem greedyVec_mem_basePolyhedron [Fintype E] {f : Finset E → K} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (σ : Fin n ≃ E) : greedyVec f σ ∈ basePolyhedron f :=
  mem_basePolyhedron_iff.mpr
    ⟨greedyVec_mem_extendedPolymatroid h0 hf σ, sum_greedyVec_univ_of_map_empty h0 σ⟩

/-- For any polymatroid rank function `f`, `greedyVec f σ ∈ polymatroid f`. -/
theorem IsPolymatroidFn.greedyVec_mem_polymatroid {f : Finset E → K} (hf : IsPolymatroidFn f)
    (σ : Fin n ≃ E) : greedyVec f σ ∈ polymatroid f :=
  mem_polymatroid_iff.mpr ⟨greedyVec_nonneg_of_monotone hf.monotone σ,
    greedyVec_mem_extendedPolymatroid hf.map_empty hf.submodular σ⟩

/-- For any polymatroid rank function `f` on `[Fintype E]`, `greedyVec f σ ∈ P(f) ∩ B(f)`. -/
theorem IsPolymatroidFn.greedyVec_mem_polymatroid_and_basePolyhedron [Fintype E]
    {f : Finset E → K} (hf : IsPolymatroidFn f) (σ : Fin n ≃ E) :
    greedyVec f σ ∈ polymatroid f ∧ greedyVec f σ ∈ basePolyhedron f :=
  ⟨hf.greedyVec_mem_polymatroid σ, _root_.greedyVec_mem_basePolyhedron hf.map_empty hf.submodular σ⟩
end EdmondsFeasibility

section SortingAndByParts
/-- Every `c : E → α` from a finite type into a linear order admits a nondecreasing enumeration. -/
theorem exists_equiv_monotone {E α : Type*} [Fintype E] [LinearOrder α] (c : E → α) :
    ∃ τ : Fin (Fintype.card E) ≃ E, Monotone (c ∘ τ) :=
  ⟨(Tuple.sort (c ∘ (Fintype.equivFin E).symm)).trans (Fintype.equivFin E).symm,
    Tuple.monotone_sort (c ∘ (Fintype.equivFin E).symm)⟩

/-- Every `w : E → α` from a finite type into a linear order admits a nonincreasing enumeration. -/
theorem exists_equiv_antitone {E α : Type*} [Fintype E] [LinearOrder α] (w : E → α) :
    ∃ σ : Fin (Fintype.card E) ≃ E, Antitone (w ∘ σ) :=
  exists_equiv_monotone (OrderDual.toDual ∘ w)

private lemma sum_sub_smul_by_parts {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (m : ℕ) (s : Fin (m + 2) → R) (v : Fin (m + 1) → M) (hs0 : s 0 = 0) :
    ∑ i : Fin (m + 1), (s i.succ - s i.castSucc) • v i =
      (∑ j : Fin m, s j.castSucc.succ • (v j.castSucc - v j.succ)) +
        s (Fin.last (m + 1)) • v (Fin.last m) := by
  simp only [sub_smul, Finset.sum_sub_distrib, smul_sub]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ s i.succ • v i),
    Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦ s i.castSucc • v i)]
  have hmid : ∑ j : Fin m, s j.succ.castSucc • v j.succ =
      ∑ j : Fin m, s j.castSucc.succ • v j.succ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
  rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, hs0, zero_smul, zero_add,
    show (Fin.last m).succ = Fin.last (m + 1) from rfl, hmid]; abel

/-- **Summation by parts along `chainPrefix`** for `σ : Fin (m + 1) ≃ E` and `w x : E → K`. -/
theorem sum_mul_eq_sum_sub_mul_chainPrefix {E K : Type*} [Fintype E] [CommRing K] {m : ℕ}
    (σ : Fin (m + 1) ≃ E) (w x : E → K) :
    ∑ e : E, w e * x e =
      (∑ j : Fin m, (w (σ j.castSucc) - w (σ j.succ)) *
        ∑ e ∈ chainPrefix σ j.castSucc.succ, x e) + w (σ (Fin.last m)) * ∑ e : E, x e := by
  classical
  let s : Fin (m + 2) → K := fun k ↦ ∑ e ∈ chainPrefix σ k, x e
  have hbij : ∑ e : E, w e * x e = ∑ i : Fin (m + 1), (s i.succ - s i.castSucc) • w (σ i) := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [s, chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i),
        add_sub_cancel_right, smul_eq_mul, mul_comm]
  rw [hbij, sum_sub_smul_by_parts m s (fun i ↦ w (σ i)) (by simp [s])]
  simp only [s, smul_eq_mul, chainPrefix_last]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) (mul_comm _ _)

private lemma sum_sub_mul_chainPrefix_le {E K : Type*} [DecidableEq E] [CommRing K] [LinearOrder K]
    [IsOrderedRing K] {f : Finset E → K} (h0 : f ∅ = 0) {w : E → K} {m : ℕ}
    {σ : Fin (m + 1) ≃ E} (hwσ : Antitone (w ∘ σ)) {x : E → K}
    (hx : ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S) :
    ∑ j : Fin m, (w (σ j.castSucc) - w (σ j.succ)) * ∑ e ∈ chainPrefix σ j.castSucc.succ, x e ≤
      ∑ j : Fin m, (w (σ j.castSucc) - w (σ j.succ)) *
        ∑ e ∈ chainPrefix σ j.castSucc.succ, greedyVec f σ e :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    ((sum_greedyVec_chainPrefix_of_map_empty h0 σ _).symm ▸ hx _)
    (sub_nonneg.mpr (hwσ (Fin.castSucc_le_succ j)))
end SortingAndByParts

section EdmondsOptimality
variable {E K : Type*} [Fintype E] [DecidableEq E] [CommRing K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ}

/-- For `f ∅ = 0` and nonincreasing `σ` for signed `w`, `greedyVec f σ` upper-bounds
`∑ e, w e * x e` over `x ∈ basePolyhedron f`. -/
theorem sum_mul_le_sum_mul_greedyVec_of_mem_basePolyhedron {f : Finset E → K} (h0 : f ∅ = 0)
    {w : E → K} {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ)) {x : E → K} (hx : x ∈ basePolyhedron f) :
    ∑ e : E, w e * x e ≤ ∑ e : E, w e * greedyVec f σ e := by
  obtain ⟨hxEP, hxTot⟩ := mem_basePolyhedron_iff.mp hx; rw [mem_extendedPolymatroid_iff] at hxEP
  cases n with
  | zero => have : IsEmpty E := σ.symm.isEmpty; simp
  | succ m =>
    rw [sum_mul_eq_sum_sub_mul_chainPrefix σ w x,
      sum_mul_eq_sum_sub_mul_chainPrefix σ w (greedyVec f σ), hxTot,
      sum_greedyVec_univ_of_map_empty h0 σ]
    exact add_le_add (sum_sub_mul_chainPrefix_le h0 hwσ hxEP) le_rfl

/-- For `f ∅ = 0`, `w ≥ 0`, and nonincreasing `σ`, `greedyVec f σ` upper-bounds `∑ e, w e * x e`
over `x ∈ extendedPolymatroid f`. -/
theorem sum_mul_le_sum_mul_greedyVec_of_mem_extendedPolymatroid {f : Finset E → K} (h0 : f ∅ = 0)
    {w : E → K} (hw : ∀ e, 0 ≤ w e) {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ)) {x : E → K}
    (hx : x ∈ extendedPolymatroid f) : ∑ e : E, w e * x e ≤ ∑ e : E, w e * greedyVec f σ e := by
  rw [mem_extendedPolymatroid_iff] at hx
  cases n with
  | zero => have : IsEmpty E := σ.symm.isEmpty; simp
  | succ m =>
    rw [sum_mul_eq_sum_sub_mul_chainPrefix σ w x,
      sum_mul_eq_sum_sub_mul_chainPrefix σ w (greedyVec f σ), sum_greedyVec_univ_of_map_empty h0 σ]
    exact add_le_add (sum_sub_mul_chainPrefix_le h0 hwσ hx)
      (mul_le_mul_of_nonneg_left (hx Finset.univ) (hw _))

/-- **Edmonds' Polymatroid Greedy Theorem (`B(f)`)**: for normalized submodular `f` and
nonincreasing `σ` for signed `w`, `greedyVec f σ ∈ B(f)` maximizes `∑ e, w e * x e` on `B(f)`. -/
theorem edmonds_greedy_basePolyhedron {f : Finset E → K} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) {w : E → K} {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ)) :
    greedyVec f σ ∈ basePolyhedron f ∧
      ∀ x ∈ basePolyhedron f, ∑ e : E, w e * x e ≤ ∑ e : E, w e * greedyVec f σ e :=
  ⟨greedyVec_mem_basePolyhedron h0 hf σ,
    fun _ hx ↦ sum_mul_le_sum_mul_greedyVec_of_mem_basePolyhedron h0 hwσ hx⟩

/-- **Edmonds' Polymatroid Greedy Theorem (`EP(f)`)**: for normalized submodular `f`, `w ≥ 0`, and
nonincreasing `σ`, `greedyVec f σ ∈ extendedPolymatroid f` maximizes `∑ e, w e * x e` on `EP(f)`. -/
theorem edmonds_greedy_extendedPolymatroid {f : Finset E → K} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) {w : E → K} (hw : ∀ e, 0 ≤ w e) {σ : Fin n ≃ E}
    (hwσ : Antitone (w ∘ σ)) :
    greedyVec f σ ∈ extendedPolymatroid f ∧
      ∀ x ∈ extendedPolymatroid f, ∑ e : E, w e * x e ≤ ∑ e : E, w e * greedyVec f σ e :=
  ⟨greedyVec_mem_extendedPolymatroid h0 hf σ,
    fun _ hx ↦ sum_mul_le_sum_mul_greedyVec_of_mem_extendedPolymatroid h0 hw hwσ hx⟩

/-- **Edmonds' Polymatroid Greedy Theorem (`P(f)`)**: for a polymatroid rank function `f`, `w ≥ 0`,
and nonincreasing `σ`, `greedyVec f σ ∈ polymatroid f` maximizes `∑ e, w e * x e` on `P(f)`. -/
theorem IsPolymatroidFn.edmonds_greedy_polymatroid {f : Finset E → K} (hf : IsPolymatroidFn f)
    {w : E → K} (hw : ∀ e, 0 ≤ w e) {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ)) :
    greedyVec f σ ∈ polymatroid f ∧
      ∀ x ∈ polymatroid f, ∑ e : E, w e * x e ≤ ∑ e : E, w e * greedyVec f σ e :=
  ⟨hf.greedyVec_mem_polymatroid σ, fun _ hx ↦
    sum_mul_le_sum_mul_greedyVec_of_mem_extendedPolymatroid hf.map_empty hw hwσ
      (polymatroid_subset_extendedPolymatroid f hx)⟩
end EdmondsOptimality

/-! ### Combinatorial greedy selection on hereditary set families -/

section HereditaryGreedy
variable {E : Type*} {n : ℕ}

/-- Combinatorial greedy selection chain `(G_k^σ)_{0 ≤ k ≤ n}` for `ℐ : Set (Finset E)`. -/
noncomputable def greedyChain (ℐ : Set (Finset E)) (σ : Fin n ≃ E) : Fin (n + 1) → Finset E := by
  classical exact Fin.induction ∅ fun i G ↦ if insert (σ i) G ∈ ℐ then insert (σ i) G else G

/-- Definitional recursion formula for `greedyChain` under decidable equality and membership. -/
theorem greedyChain_def [DecidableEq E] (ℐ : Set (Finset E)) [DecidablePred (· ∈ ℐ)]
    (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    greedyChain ℐ σ k = Fin.induction ∅ (fun i G ↦
      if insert (σ i) G ∈ ℐ then insert (σ i) G else G) k := by
  dsimp only [greedyChain]; congr 1; funext i G
  obtain rfl : Classical.decEq E = ‹DecidableEq E› := Subsingleton.elim _ _; congr 1

/-- At step `0`, the combinatorial greedy chain starts at the empty set. -/
@[simp, grind =] theorem greedyChain_zero (ℐ : Set (Finset E)) (σ : Fin n ≃ E) :
    greedyChain ℐ σ 0 = ∅ := by
  classical
  rw [greedyChain_def]
  exact Fin.induction_zero _ _

/-- Stepwise `ite` recursion for `greedyChain` under decidable equality and membership. -/
theorem greedyChain_succ [DecidableEq E] (ℐ : Set (Finset E)) [DecidablePred (· ∈ ℐ)]
    (σ : Fin n ≃ E) (i : Fin n) :
    greedyChain ℐ σ i.succ = if insert (σ i) (greedyChain ℐ σ i.castSucc) ∈ ℐ then
      insert (σ i) (greedyChain ℐ σ i.castSucc) else greedyChain ℐ σ i.castSucc := by
  rw [greedyChain_def, Fin.induction_succ, ← greedyChain_def]

/-- When inserting `σ i` preserves membership in `ℐ`, `greedyChain` accepts `σ i`. -/
theorem greedyChain_succ_of_mem [DecidableEq E] {ℐ : Set (Finset E)} {σ : Fin n ≃ E} {i : Fin n}
    (h : insert (σ i) (greedyChain ℐ σ i.castSucc) ∈ ℐ) :
    greedyChain ℐ σ i.succ = insert (σ i) (greedyChain ℐ σ i.castSucc) := by
  classical rw [greedyChain_succ, ite_eq_left h]

/-- When inserting `σ i` leaves `ℐ`, `greedyChain` skips `σ i`. -/
theorem greedyChain_succ_of_notMem [DecidableEq E] {ℐ : Set (Finset E)} {σ : Fin n ≃ E} {i : Fin n}
    (h : insert (σ i) (greedyChain ℐ σ i.castSucc) ∉ ℐ) :
    greedyChain ℐ σ i.succ = greedyChain ℐ σ i.castSucc := by
  classical rw [greedyChain_succ, ite_eq_right h]

/-- Final greedy subset `G^σ = G_n^σ` selected from `ℐ` along `σ : Fin n ≃ E`. -/
noncomputable def greedyFinset (ℐ : Set (Finset E)) (σ : Fin n ≃ E) : Finset E :=
  greedyChain ℐ σ (Fin.last n)

/-- Definitional formula for `greedyFinset`. -/
theorem greedyFinset_def (ℐ : Set (Finset E)) (σ : Fin n ≃ E) :
    greedyFinset ℐ σ = greedyChain ℐ σ (Fin.last n) := rfl

/-- At every step `k`, `greedyChain ℐ σ k ⊆ chainPrefix σ k`. -/
theorem greedyChain_subset_chainPrefix (ℐ : Set (Finset E)) (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    greedyChain ℐ σ k ⊆ chainPrefix σ k := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [chainPrefix_succ]; by_cases h : insert (σ i) (greedyChain ℐ σ i.castSucc) ∈ ℐ
    · rw [greedyChain_succ_of_mem h]; exact Finset.insert_subset_insert (σ i) ih
    · rw [greedyChain_succ_of_notMem h]; exact ih.trans (Finset.subset_insert _ _)

/-- `greedyChain ℐ σ` is monotone with respect to subset inclusion. -/
theorem greedyChain_mono (ℐ : Set (Finset E)) (σ : Fin n ≃ E) : Monotone (greedyChain ℐ σ) := by
  classical
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  by_cases h : insert (σ i) (greedyChain ℐ σ i.castSucc) ∈ ℐ
  · rw [greedyChain_succ_of_mem h]; exact Finset.subset_insert _ _
  · rw [greedyChain_succ_of_notMem h]

/-- Intersecting `greedyFinset ℐ σ` with `chainPrefix σ k` recovers stage `greedyChain ℐ σ k`. -/
@[simp, grind =] theorem greedyFinset_inter_chainPrefix [DecidableEq E] (ℐ : Set (Finset E))
    (σ : Fin n ≃ E) (k : Fin (n + 1)) : greedyFinset ℐ σ ∩ chainPrefix σ k = greedyChain ℐ σ k := by
  have hstep : ∀ m : Fin (n + 1), k ≤ m →
      greedyChain ℐ σ m ∩ chainPrefix σ k = greedyChain ℐ σ k := fun m ↦ by
    induction m using Fin.induction with
    | zero => intro hkm; obtain rfl : k = 0 := le_bot_iff.mp hkm; simp
    | succ i ih =>
      intro hkm; rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact Finset.inter_eq_left.mpr (greedyChain_subset_chainPrefix ℐ σ i.succ)
      · have hki : k ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
        have hnotMem : σ i ∉ chainPrefix σ k :=
          fun hmem ↦ notMem_chainPrefix_castSucc σ i (chainPrefix_mono σ hki hmem)
        by_cases h : insert (σ i) (greedyChain ℐ σ i.castSucc) ∈ ℐ
        · rw [greedyChain_succ_of_mem h, Finset.insert_inter_of_notMem hnotMem, ih hki]
        · rw [greedyChain_succ_of_notMem h, ih hki]
  exact hstep (Fin.last n) (Fin.le_last k)

/-- Whenever `∅ ∈ ℐ`, every stage `greedyChain ℐ σ k` belongs to `ℐ`. -/
theorem greedyChain_mem {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ) (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    greedyChain ℐ σ k ∈ ℐ := by
  classical
  induction k using Fin.induction with
  | zero => simpa using h0
  | succ i ih =>
    by_cases h : insert (σ i) (greedyChain ℐ σ i.castSucc) ∈ ℐ
    · rwa [greedyChain_succ_of_mem h]
    · rwa [greedyChain_succ_of_notMem h]

/-- Whenever `∅ ∈ ℐ`, `greedyFinset ℐ σ ∈ ℐ`. -/
theorem greedyFinset_mem {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ) (σ : Fin n ≃ E) :
    greedyFinset ℐ σ ∈ ℐ := greedyChain_mem h0 σ (Fin.last n)

/-- On any nonempty hereditary family `ℐ`, `greedyFinset ℐ σ` is inclusion-maximal in `ℐ`. -/
theorem maximal_greedyFinset {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    (hhered : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) (σ : Fin n ≃ E) :
    Maximal (· ∈ ℐ) (greedyFinset ℐ σ) := by
  classical
  refine ⟨greedyFinset_mem h0 σ, fun J hJ hGJ e heJ ↦ ?_⟩
  by_contra heG; let i : Fin n := σ.symm e
  have hsub : insert (σ i) (greedyChain ℐ σ i.castSucc) ⊆ J :=
    Finset.insert_subset (by simpa [i] using heJ)
      ((greedyChain_mono ℐ σ (Fin.le_last i.castSucc)).trans hGJ)
  have hin : σ i ∈ greedyChain ℐ σ i.succ := by
    rw [greedyChain_succ_of_mem (hhered hsub hJ)]; exact Finset.mem_insert_self _ _
  exact heG (by simpa [i, greedyFinset_def] using greedyChain_mono ℐ σ (Fin.le_last i.succ) hin)

private lemma sum_finset_eq_sum_card_inter_sub [DecidableEq E] {K : Type*} [AddCommGroup K]
    {m : ℕ} (σ : Fin (m + 1) ≃ E) (w : E → K) (I : Finset E) :
    ∑ e ∈ I, w e = (∑ j : Fin m, (I ∩ chainPrefix σ j.castSucc.succ).card •
      (w (σ j.castSucc) - w (σ j.succ))) + I.card • w (σ (Fin.last m)) := by
  let s : Fin (m + 2) → ℤ := fun k ↦ ((I ∩ chainPrefix σ k).card : ℤ)
  have hstep : ∀ i : Fin (m + 1),
      (s i.succ - s i.castSucc) • w (σ i) = if σ i ∈ I then w (σ i) else 0 := fun i ↦ by
    simp only [s, chainPrefix_succ]
    by_cases hi : σ i ∈ I
    · have hnotMem : σ i ∉ I ∩ chainPrefix σ i.castSucc :=
        fun h ↦ notMem_chainPrefix_castSucc σ i (Finset.mem_inter.mp h).2
      rw [Finset.inter_insert_of_mem hi, Finset.card_insert_of_notMem hnotMem]; push_cast; simp [hi]
    · simp [Finset.inter_insert_of_notMem hi, hi]
  have hsumI : ∑ e ∈ I, w e = ∑ i : Fin (m + 1), (s i.succ - s i.castSucc) • w (σ i) := by
    simp only [hstep, ← Finset.sum_filter]
    exact Finset.sum_bij (fun e _ ↦ σ.symm e) (fun e he ↦ by simp [he])
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun i hi ↦ ⟨σ i, by simpa using hi, σ.symm_apply_apply i⟩) (fun _ _ ↦ by simp)
  rw [hsumI, sum_sub_smul_by_parts m s (fun i ↦ w (σ i)) (by simp [s])]
  simp only [s, Finset.inter_eq_left.mpr (subset_chainPrefix_last σ I), natCast_zsmul]
end HereditaryGreedy

/-! ### Matroid greedy optimality and finite-ground restriction -/

namespace Matroid

section MatroidGreedy
variable {E K : Type*} {n : ℕ}

/-- Every stage of `greedyChain` for `{S | M.Indep (S : Set E)}` is independent in `M`. -/
theorem indep_greedyChain (M : Matroid E) (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    M.Indep ((greedyChain {S : Finset E | M.Indep (S : Set E)} σ k : Finset E) : Set E) :=
  greedyChain_mem (by simp : (∅ : Finset E) ∈ {S : Finset E | M.Indep (S : Set E)}) σ k

/-- `greedyFinset` for `{S | M.Indep (S : Set E)}` is independent in `M`. -/
theorem indep_greedyFinset (M : Matroid E) (σ : Fin n ≃ E) :
    M.Indep ((greedyFinset {S : Finset E | M.Indep (S : Set E)} σ : Finset E) : Set E) :=
  M.indep_greedyChain σ (Fin.last n)

/-- **Matroid Greedy Prefix-Rank Invariant**: stage `k` has size `M.finsetRk (chainPrefix σ k)`. -/
@[simp] theorem card_greedyChain_indep_eq_finsetRk (M : Matroid E) (σ : Fin n ≃ E)
    (k : Fin (n + 1)) : (greedyChain {S : Finset E | M.Indep (S : Set E)} σ k).card =
      M.finsetRk (chainPrefix σ k) := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [chainPrefix_succ]
    set G := greedyChain {S : Finset E | M.Indep (S : Set E)} σ i.castSucc
    set P := chainPrefix σ i.castSucc
    have hGP : G ⊆ P := greedyChain_subset_chainPrefix _ σ i.castSucc
    have hG_rk : M.finsetRk G = G.card := (M.indep_greedyChain σ i.castSucc).finsetRk_eq_card
    have hiP : σ i ∉ P := notMem_chainPrefix_castSucc σ i
    have hiG : σ i ∉ G := fun h ↦ hiP (hGP h)
    by_cases hmem : M.Indep ((insert (σ i) G : Finset E) : Set E)
    · rw [greedyChain_succ_of_mem hmem, Finset.card_insert_of_notMem hiG, ih]
      have hc : (insert (σ i) G).card = M.finsetRk P + 1 := by
        rw [Finset.card_insert_of_notMem hiG, ih]
      exact le_antisymm (hc ▸ hmem.card_le_finsetRk_of_subset (Finset.insert_subset_insert _ hGP))
        (M.finsetRk_insert_le (σ i) P)
    · rw [greedyChain_succ_of_notMem hmem, ih]
      have hne : M.finsetRk (insert (σ i) G) ≠ G.card + 1 :=
        Finset.card_insert_of_notMem hiG ▸ mt (M.indep_coe_finset_iff_finsetRk_eq_card _).mpr hmem
      have hle := (M.finsetRk_le_card (insert (σ i) G)).trans_eq (Finset.card_insert_of_notMem hiG)
      have hge := hG_rk ▸ M.finsetRk_mono (Finset.subset_insert (σ i) G)
      have hsub := M.finsetRk_submod (insert (σ i) G) P
      rw [Finset.insert_union, Finset.union_eq_right.mpr hGP, Finset.insert_inter_of_notMem hiP,
        Finset.inter_eq_left.mpr hGP, hG_rk] at hsub
      have hmonoP := M.finsetRk_mono (Finset.subset_insert (σ i) P); omega

/-- Greedy selection along any enumeration `σ : Fin n ≃ E` produces a base of `M`. -/
theorem isBase_greedyFinset (M : Matroid E) (σ : Fin n ≃ E) :
    M.IsBase ((greedyFinset {S : Finset E | M.Indep (S : Set E)} σ : Finset E) : Set E) := by
  classical
  have : Fintype E := Fintype.ofEquiv (Fin n) σ
  have hmax := maximal_greedyFinset (ℐ := {S : Finset E | M.Indep (S : Set E)})
    (by simp) (fun _ _ hAB hB ↦ hB.subset (Finset.coe_subset.mpr hAB)) σ
  refine M.isBase_iff_maximal_indep.mpr ⟨hmax.prop, fun J hJ hsub ↦ ?_⟩
  have hsub' : greedyFinset {S : Finset E | M.Indep (S : Set E)} σ ⊆ J.toFinset :=
    fun _ he ↦ Set.mem_toFinset.mpr (hsub he)
  simp [← le_antisymm (hmax.le_of_ge (by simpa using hJ) hsub') hsub']

/-- On `[Fintype E]`, `greedyFinset` on the independent sets of `M` has cardinality
`M.finsetRk Finset.univ`. -/
@[simp] theorem card_greedyFinset_indep_eq_finsetRk_univ [Fintype E] (M : Matroid E)
    (σ : Fin n ≃ E) :
    (greedyFinset {S : Finset E | M.Indep (S : Set E)} σ).card = M.finsetRk Finset.univ := by
  rw [greedyFinset_def, M.card_greedyChain_indep_eq_finsetRk, chainPrefix_last]

private lemma sum_card_inter_sub_le_greedy [DecidableEq E] [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] (M : Matroid E) {w : E → K} {m : ℕ} {σ : Fin (m + 1) ≃ E}
    (hwσ : Antitone (w ∘ σ)) {I : Finset E} (hI : M.Indep (I : Set E)) :
    ∑ j : Fin m, (I ∩ chainPrefix σ j.castSucc.succ).card • (w (σ j.castSucc) - w (σ j.succ)) ≤
      ∑ j : Fin m, (greedyFinset {S : Finset E | M.Indep (S : Set E)} σ ∩
        chainPrefix σ j.castSucc.succ).card • (w (σ j.castSucc) - w (σ j.succ)) :=
  Finset.sum_le_sum fun j _ ↦ nsmul_le_nsmul_left (sub_nonneg.mpr (hwσ (Fin.castSucc_le_succ j)))
    (by rw [greedyFinset_inter_chainPrefix, M.card_greedyChain_indep_eq_finsetRk]
        exact (hI.subset (by simp)).card_le_finsetRk_of_subset Finset.inter_subset_right)

/-- **Rado–Edmonds Signed Base Optimality**: nonincreasing `σ` maximizes `∑ e ∈ B, w e` on bases. -/
theorem sum_le_sum_greedyFinset_of_isBase [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (M : Matroid E) {w : E → K} {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ)) {B : Finset E}
    (hB : M.IsBase (B : Set E)) :
    ∑ e ∈ B, w e ≤ ∑ e ∈ greedyFinset {S : Finset E | M.Indep (S : Set E)} σ, w e := by
  classical
  have : Fintype E := Fintype.ofEquiv (Fin n) σ
  cases n with
  | zero =>
    have : IsEmpty E := σ.symm.isEmpty
    simp [Finset.eq_empty_of_isEmpty B, Finset.eq_empty_of_isEmpty (greedyFinset _ σ)]
  | succ m =>
    rw [sum_finset_eq_sum_card_inter_sub σ w B,
      sum_finset_eq_sum_card_inter_sub σ w (greedyFinset _ σ), hB.card_eq_finsetRk_univ,
      M.card_greedyFinset_indep_eq_finsetRk_univ σ]
    exact add_le_add (M.sum_card_inter_sub_le_greedy hwσ hB.indep) le_rfl

/-- **Rado–Edmonds Minimum-Cost Base Optimality**: nondecreasing `τ` minimizes `∑ e ∈ B, c e`. -/
theorem sum_greedyFinset_le_sum_of_isBase [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (M : Matroid E) {c : E → K} {τ : Fin n ≃ E} (hcτ : Monotone (c ∘ τ)) {B : Finset E}
    (hB : M.IsBase (B : Set E)) :
    ∑ e ∈ greedyFinset {S : Finset E | M.Indep (S : Set E)} τ, c e ≤ ∑ e ∈ B, c e := by
  have hneg := M.sum_le_sum_greedyFinset_of_isBase (w := fun e ↦ -c e)
    (fun _ _ hij ↦ neg_le_neg (hcτ hij)) hB
  simp only [Finset.sum_neg_distrib] at hneg; exact neg_le_neg_iff.mp hneg

/-- **Rado–Edmonds Nonnegative Independent Optimality**: for `w ≥ 0` and nonincreasing `σ`,
`greedyFinset` maximizes `∑ e ∈ I, w e` over all independent sets `I` of `M`. -/
theorem sum_le_sum_greedyFinset_of_indep [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (M : Matroid E) {w : E → K} (hw : ∀ e, 0 ≤ w e) {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ))
    {I : Finset E} (hI : M.Indep (I : Set E)) :
    ∑ e ∈ I, w e ≤ ∑ e ∈ greedyFinset {S : Finset E | M.Indep (S : Set E)} σ, w e := by
  classical
  have : Fintype E := Fintype.ofEquiv (Fin n) σ
  cases n with
  | zero =>
    have : IsEmpty E := σ.symm.isEmpty
    simp [Finset.eq_empty_of_isEmpty I, Finset.eq_empty_of_isEmpty (greedyFinset _ σ)]
  | succ m =>
    rw [sum_finset_eq_sum_card_inter_sub σ w I,
      sum_finset_eq_sum_card_inter_sub σ w (greedyFinset _ σ),
      M.card_greedyFinset_indep_eq_finsetRk_univ σ]
    exact add_le_add (M.sum_card_inter_sub_le_greedy hwσ hI)
      (nsmul_le_nsmul_left (hw _) (hI.card_le_finsetRk_of_subset (Finset.subset_univ I)))

/-- Filtering `greedyFinset` to elements of positive weight preserves independence in `M`. -/
theorem indep_filter_pos_greedyFinset [LinearOrder K] [Zero K] (M : Matroid E) (w : E → K)
    (σ : Fin n ≃ E) : M.Indep (((greedyFinset {S : Finset E | M.Indep (S : Set E)} σ).filter
      (fun e ↦ 0 < w e) : Finset E) : Set E) :=
  (M.indep_greedyFinset σ).subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))

/-- Filtering `greedyFinset` to `{e | 0 < w e}` maximizes `∑ e ∈ I, w e` for signed `w`. -/
theorem sum_le_sum_filter_pos_greedyFinset_of_indep [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] (M : Matroid E) {w : E → K} {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ))
    {I : Finset E} (hI : M.Indep (I : Set E)) :
    ∑ e ∈ I, w e ≤ ∑ e ∈ (greedyFinset {S : Finset E | M.Indep (S : Set E)} σ).filter
      (fun e ↦ 0 < w e), w e := by
  let wPos : E → K := fun e ↦ max (w e) 0
  have hle1 : ∑ e ∈ I, w e ≤ ∑ e ∈ I, wPos e := Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
  have hle2 := M.sum_le_sum_greedyFinset_of_indep (w := wPos) (fun _ ↦ le_max_right _ _)
    (fun _ _ hij ↦ max_le_max_right 0 (hwσ hij)) hI
  refine hle1.trans (hle2.trans_eq ?_)
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hpos : 0 < w e <;> simp [wPos, hpos, le_of_lt, not_lt.mp]
end MatroidGreedy

section MatroidGreedyFinsetOn
variable {α K : Type*} {n : ℕ}

/-- Combinatorial greedy selection for `M : Matroid α` restricted to `U : Finset α` along `σ`. -/
noncomputable def greedyFinsetOn (M : Matroid α) (U : Finset α) (σ : Fin n ≃ ↥U) : Finset α :=
  (greedyFinset {S : Finset ↥U | (M.restrictSubtype (U : Set α)).Indep (S : Set ↥U)} σ).map
    (Function.Embedding.subtype _)

/-- Definitional formula for `Matroid.greedyFinsetOn`. -/
theorem greedyFinsetOn_def (M : Matroid α) (U : Finset α) (σ : Fin n ≃ ↥U) :
    M.greedyFinsetOn U σ = (greedyFinset {S : Finset ↥U |
      (M.restrictSubtype (U : Set α)).Indep (S : Set ↥U)} σ).map (.subtype _) := rfl

/-- `M.greedyFinsetOn U σ` is contained in `U`. -/
theorem greedyFinsetOn_subset (M : Matroid α) (U : Finset α) (σ : Fin n ≃ ↥U) :
    M.greedyFinsetOn U σ ⊆ U := by
  intro e he; rw [greedyFinsetOn_def, Finset.mem_map] at he; obtain ⟨x, -, rfl⟩ := he; exact x.prop

/-- `M.greedyFinsetOn U σ` is independent in `M`. -/
theorem indep_greedyFinsetOn (M : Matroid α) (U : Finset α) (σ : Fin n ≃ ↥U) :
    M.Indep ((M.greedyFinsetOn U σ : Finset α) : Set α) := by
  have hI := restrictSubtype_indep_iff.mp ((M.restrictSubtype (U : Set α)).indep_greedyFinset σ)
  rwa [greedyFinsetOn_def, Finset.coe_map, Function.Embedding.coe_subtype]

/-- `M.greedyFinsetOn U σ` is a basis (`IsBasis'`) of `(U : Set α)` in `M`. -/
theorem isBasis'_greedyFinsetOn (M : Matroid α) (U : Finset α) (σ : Fin n ≃ ↥U) :
    M.IsBasis' ((M.greedyFinsetOn U σ : Finset α) : Set α) (U : Set α) := by
  have hB := restrictSubtype_isBase_iff.mp ((M.restrictSubtype (U : Set α)).isBase_greedyFinset σ)
  rwa [greedyFinsetOn_def, Finset.coe_map, Function.Embedding.coe_subtype]

/-- Whenever `M.E ⊆ (U : Set α)`, `M.greedyFinsetOn U σ` is a base of `M`. -/
theorem isBase_greedyFinsetOn {M : Matroid α} {U : Finset α} (hE : M.E ⊆ (U : Set α))
    (σ : Fin n ≃ ↥U) : M.IsBase ((M.greedyFinsetOn U σ : Finset α) : Set α) := by
  simpa only [isBasis'_iff_isBasis_inter_ground, Set.inter_eq_self_of_subset_right hE,
    isBasis_ground_iff] using M.isBasis'_greedyFinsetOn U σ

/-- When `M.E ⊆ U` and `σ` orders `w` nonincreasingly on `U`, `M.greedyFinsetOn U σ` maximizes
`∑ e ∈ B, w e` over all bases `B` of `M`. -/
theorem sum_le_sum_greedyFinsetOn_of_isBase [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {M : Matroid α} {U : Finset α} (hE : M.E ⊆ (U : Set α)) {w : α → K} {σ : Fin n ≃ ↥U}
    (hwσ : Antitone (fun i ↦ w (σ i))) {B : Finset α} (hB : M.IsBase (B : Set α)) :
    ∑ e ∈ B, w e ≤ ∑ e ∈ M.greedyFinsetOn U σ, w e := by
  classical
  have hBU : B ⊆ U := Finset.coe_subset.mp (hB.subset_ground.trans hE)
  have hB' : (M.restrictSubtype (U : Set α)).IsBase
      ((B.subtype (· ∈ (U : Set α)) : Finset ↥U) : Set ↥U) := by
    rwa [restrictSubtype_isBase_iff, ← Function.Embedding.coe_subtype, ← Finset.coe_map,
      Finset.subtype_map_of_mem (p := (· ∈ (U : Set α))) hBU, isBasis'_iff_isBasis_inter_ground,
      Set.inter_eq_self_of_subset_right hE, isBasis_ground_iff]
  have hle := (M.restrictSubtype (U : Set α)).sum_le_sum_greedyFinset_of_isBase
    (w := fun x : ↥U ↦ w x.val) hwσ hB'
  rw [Finset.sum_subtype_of_mem (p := (· ∈ (U : Set α))) w hBU] at hle
  rwa [greedyFinsetOn_def, Finset.sum_map]

/-- When `M.E ⊆ U` and `τ` orders `c` nondecreasingly on `U`, `M.greedyFinsetOn U τ` minimizes
`∑ e ∈ B, c e` over all bases `B` of `M`. -/
theorem sum_greedyFinsetOn_le_sum_of_isBase [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {M : Matroid α} {U : Finset α} (hE : M.E ⊆ (U : Set α)) {c : α → K} {τ : Fin n ≃ ↥U}
    (hcτ : Monotone (fun i ↦ c (τ i))) {B : Finset α} (hB : M.IsBase (B : Set α)) :
    ∑ e ∈ M.greedyFinsetOn U τ, c e ≤ ∑ e ∈ B, c e := by
  have hneg := M.sum_le_sum_greedyFinsetOn_of_isBase hE
    (w := fun e ↦ -c e) (fun _ _ hij ↦ neg_le_neg (hcτ hij)) hB
  simp only [Finset.sum_neg_distrib] at hneg; exact neg_le_neg_iff.mp hneg

/-- When `w ≥ 0` on `U` and `σ` orders `w` nonincreasingly on `U`, `M.greedyFinsetOn U σ` maximizes
`∑ e ∈ I, w e` over all independent subsets `I ⊆ U` of `M`. -/
theorem sum_le_sum_greedyFinsetOn_of_indep [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (M : Matroid α) {U : Finset α} {w : α → K} (hw : ∀ e ∈ U, 0 ≤ w e) {σ : Fin n ≃ ↥U}
    (hwσ : Antitone (fun i ↦ w (σ i))) {I : Finset α} (hI : M.Indep (I : Set α)) (hIU : I ⊆ U) :
    ∑ e ∈ I, w e ≤ ∑ e ∈ M.greedyFinsetOn U σ, w e := by
  classical
  have hI' : (M.restrictSubtype (U : Set α)).Indep
      ((I.subtype (· ∈ (U : Set α)) : Finset ↥U) : Set ↥U) := by
    rwa [restrictSubtype_indep_iff, ← Function.Embedding.coe_subtype, ← Finset.coe_map,
      Finset.subtype_map_of_mem (p := (· ∈ (U : Set α))) hIU]
  have hle := (M.restrictSubtype (U : Set α)).sum_le_sum_greedyFinset_of_indep
    (w := fun x : ↥U ↦ w x.val) (fun x ↦ hw x.val x.prop) hwσ hI'
  rw [Finset.sum_subtype_of_mem (p := (· ∈ (U : Set α))) w hIU] at hle
  rwa [greedyFinsetOn_def, Finset.sum_map]
end MatroidGreedyFinsetOn
end Matroid

/-! ### Rado–Edmonds matroid greedy characterization -/

section RadoEdmondsAugment
variable {E : Type*} [DecidableEq E]

/-- A nonempty hereditary family `ℐ : Set (Finset E)` is a matroid's finite independent sets iff it
satisfies finite augmentation. -/
theorem exists_matroid_indep_iff_augment {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    (hhered : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) :
    (∃ M : Matroid E, ∀ S : Finset E, M.Indep (S : Set E) ↔ S ∈ ℐ) ↔
      ∀ ⦃I J : Finset E⦄, I ∈ ℐ → J ∈ ℐ → I.card < J.card → ∃ e ∈ J \ I, insert e I ∈ ℐ := by
  refine ⟨fun ⟨M, hM⟩ I J hI hJ hlt ↦ ?_, fun haug ↦ ?_⟩
  · obtain ⟨e, heJ, heI, hins⟩ := ((hM I).mpr hI).augment_finset ((hM J).mpr hJ) hlt
    exact ⟨e, Finset.mem_sdiff.mpr ⟨heJ, heI⟩, (hM (insert e I)).mp (by simpa using hins)⟩
  · let M₀ := IndepMatroid.ofFinset (Set.univ : Set E) (· ∈ ℐ) h0 (fun _ _ hJ hIJ ↦ hhered hIJ hJ)
      (fun _ _ hI hJ hlt ↦ by
        obtain ⟨e, he, hins⟩ := haug hI hJ hlt
        exact ⟨e, (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2, hins⟩)
      (fun _ _ ↦ Set.subset_univ _)
    exact ⟨M₀.matroid, fun _ ↦
      IndepMatroid.matroid_indep_iff.trans (IndepMatroid.ofFinset_indep _ _ _ _ _ _)⟩
end RadoEdmondsAugment

section RadoEdmonds
variable {E K : Type*} [Fintype E] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
  [Nontrivial K]

/-- **Rado–Edmonds Augmentation–Greedy Equivalence** over any nontrivial linearly ordered abelian
group `K`. -/
theorem rado_edmonds_augment_iff_greedy [DecidableEq E] {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    (hhered : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) :
    (∀ ⦃I J : Finset E⦄, I ∈ ℐ → J ∈ ℐ → I.card < J.card → ∃ e ∈ J \ I, insert e I ∈ ℐ) ↔
      ∀ (w : E → K), (∀ e, 0 ≤ w e) → ∀ (σ : Fin (Fintype.card E) ≃ E), Antitone (w ∘ σ) →
        ∀ I ∈ ℐ, ∑ e ∈ I, w e ≤ ∑ e ∈ greedyFinset ℐ σ, w e := by
  refine ⟨fun haug w hw σ hwσ I hI ↦ ?_, fun hgreedy I J hI hJ hlt ↦ ?_⟩
  · obtain ⟨M, hM⟩ := (exists_matroid_indep_iff_augment h0 hhered).mpr haug
    have hset : {S : Finset E | M.Indep (S : Set E)} = ℐ := by ext S; exact hM S
    rw [← hset]; exact M.sum_le_sum_greedyFinset_of_indep hw hwσ ((hM I).mpr hI)
  · by_contra hnot; push Not at hnot
    obtain ⟨x, y, hxy⟩ := exists_pair_ne K
    obtain ⟨a, ha⟩ : ∃ a : K, 0 < a :=
      (lt_or_gt_of_ne hxy).elim (fun h ↦ ⟨y - x, sub_pos.mpr h⟩) (fun h ↦ ⟨x - y, sub_pos.mpr h⟩)
    let k : ℕ := I.card
    let w : E → K := fun e ↦ if e ∈ I then (k + 2) • a else if e ∈ J then (k + 1) • a else 0
    have hw_nonneg : ∀ e, 0 ≤ w e := fun e ↦ by
      simp only [w]; split_ifs; exacts [nsmul_nonneg ha.le _, nsmul_nonneg ha.le _, le_rfl]
    obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
    obtain ⟨hkI, hprefI⟩ := chainPrefix_eq_of_gt σ w hwσ I fun u hu v hv ↦ by
      simp only [w, hu, hv, ↓reduceIte]; split_ifs
      exacts [nsmul_lt_nsmul_left ha (by omega), nsmul_pos ha (by omega)]
    obtain ⟨hkIJ, hprefIJ⟩ := chainPrefix_eq_of_gt σ w hwσ (I ∪ J) fun u hu v hv ↦ by
      have hvI : v ∉ I := fun h ↦ hv (Finset.mem_union_left J h)
      have hvJ : v ∉ J := fun h ↦ hv (Finset.mem_union_right I h)
      simp only [w, hvI, hvJ, ↓reduceIte]; by_cases huI : u ∈ I
      · simpa [huI] using nsmul_pos ha (by omega : k + 2 ≠ 0)
      · simpa [huI, (Finset.mem_union.mp hu).resolve_left huI] using
          nsmul_pos ha (by omega : k + 1 ≠ 0)
    let k₁ : Fin (Fintype.card E + 1) := ⟨I.card, hkI⟩
    let k₂ : Fin (Fintype.card E + 1) := ⟨(I ∪ J).card, hkIJ⟩
    have hstage1 : ∀ q : Fin (Fintype.card E + 1), q ≤ k₁ →
        greedyChain ℐ σ q = chainPrefix σ q := fun q ↦ by
      induction q using Fin.induction with
      | zero => intro _; simp
      | succ i ih =>
        intro hq; have hprev := ih ((Fin.castSucc_le_succ i).trans hq)
        have hsubI : insert (σ i) (greedyChain ℐ σ i.castSucc) ⊆ I := by
          rw [hprev, ← chainPrefix_succ, ← hprefI]; exact chainPrefix_mono σ hq
        rw [greedyChain_succ_of_mem (hhered hsubI hI), hprev, chainPrefix_succ]
    have hstage2 : ∀ q : Fin (Fintype.card E + 1), k₁ ≤ q → q ≤ k₂ →
        greedyChain ℐ σ q = I := fun q ↦ by
      induction q using Fin.induction with
      | zero =>
        intro hk₁0 _; rw [← hprefI, show (⟨I.card, hkI⟩ : Fin _) = 0 from le_bot_iff.mp hk₁0,
          chainPrefix_zero, greedyChain_zero]
      | succ i ih =>
        intro hk₁ hq₂; rcases eq_or_lt_of_le hk₁ with heq | hgt
        · rw [← heq, hstage1 k₁ le_rfl, hprefI]
        · have hk₁_cast : k₁ ≤ i.castSucc := Fin.le_castSucc_iff.mpr hgt
          have hprev := ih hk₁_cast ((Fin.castSucc_le_succ i).trans hq₂)
          have hnotI : σ i ∉ I := by
            rw [← hprefI, mem_chainPrefix_iff, Equiv.symm_apply_apply]
            exact Nat.not_lt.mpr (Fin.le_iff_val_le_val.mp hk₁_cast)
          have hmemIJ : σ i ∈ I ∪ J := hprefIJ ▸ chainPrefix_mono σ hq₂
            (by rw [chainPrefix_succ]; exact Finset.mem_insert_self _ _)
          have hrej : insert (σ i) (greedyChain ℐ σ i.castSucc) ∉ ℐ := hprev.symm ▸ hnot (σ i)
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hmemIJ).resolve_left hnotI, hnotI⟩)
          rw [greedyChain_succ_of_notMem hrej, hprev]
    have hG_inter : greedyFinset ℐ σ ∩ (I ∪ J) = I := by
      rw [← hprefIJ, greedyFinset_inter_chainPrefix]
      exact hstage2 k₂ (Fin.le_iff_val_le_val.mpr (Finset.card_le_card Finset.subset_union_left))
        le_rfl
    have hsumG : ∑ e ∈ greedyFinset ℐ σ, w e = (k * (k + 2)) • a := by
      have hsplit : ∑ e ∈ greedyFinset ℐ σ, w e = ∑ e ∈ greedyFinset ℐ σ ∩ (I ∪ J), w e := by
        refine (Finset.sum_subset Finset.inter_subset_left fun e heG heInt ↦ ?_).symm
        have heIJ : e ∉ I ∪ J := fun h ↦ heInt (Finset.mem_inter.mpr ⟨heG, h⟩)
        dsimp only [w]; rw [ite_eq_right (fun h ↦ heIJ (Finset.mem_union_left J h)),
          ite_eq_right (fun h ↦ heIJ (Finset.mem_union_right I h))]
      rw [hsplit, hG_inter, Finset.sum_congr rfl (fun _ he ↦ ite_eq_left he), Finset.sum_const,
        mul_nsmul']
    have hsumJ : ((k + 1) * (k + 1)) • a ≤ ∑ e ∈ J, w e := by
      refine (nsmul_le_nsmul_left ha.le (Nat.mul_le_mul_right (k + 1) hlt)).trans ?_
      rw [mul_nsmul', ← Finset.sum_const]; refine Finset.sum_le_sum fun e heJ ↦ ?_
      by_cases heI : e ∈ I
      · simp only [w, heI, ↓reduceIte]; exact nsmul_le_nsmul_left ha.le (by omega)
      · simp [w, heI, heJ]
    have hk_lt : k * (k + 2) < (k + 1) * (k + 1) := by
      have : k * (k + 2) + 1 = (k + 1) * (k + 1) := by ring
      omega
    exact ((nsmul_lt_nsmul_left ha hk_lt).trans_le
      (hsumJ.trans (hgreedy w hw_nonneg σ hwσ J hJ))).ne hsumG.symm

/-- **Rado–Edmonds Matroid Greedy Characterization**: a nonempty hereditary family `ℐ` on
`[Fintype E]` comes from a matroid iff `greedyFinset ℐ σ` is optimal for all `w ≥ 0` in `K`. -/
theorem rado_edmonds_matroid_iff_greedy {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    (hhered : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) :
    (∃ M : Matroid E, ∀ S : Finset E, M.Indep (S : Set E) ↔ S ∈ ℐ) ↔
      ∀ (w : E → K), (∀ e, 0 ≤ w e) → ∀ (σ : Fin (Fintype.card E) ≃ E), Antitone (w ∘ σ) →
        ∀ I ∈ ℐ, ∑ e ∈ I, w e ≤ ∑ e ∈ greedyFinset ℐ σ, w e := by
  classical
  exact (exists_matroid_indep_iff_augment h0 hhered).trans
    (rado_edmonds_augment_iff_greedy h0 hhered)

/-- Three-way `TFAE` form of the Rado–Edmonds characterization. -/
theorem rado_edmonds_tfae [DecidableEq E] {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    (hhered : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) :
    [∃ M : Matroid E, ∀ S : Finset E, M.Indep (S : Set E) ↔ S ∈ ℐ,
      ∀ ⦃I J : Finset E⦄, I ∈ ℐ → J ∈ ℐ → I.card < J.card → ∃ e ∈ J \ I, insert e I ∈ ℐ,
      ∀ (w : E → K), (∀ e, 0 ≤ w e) → ∀ (σ : Fin (Fintype.card E) ≃ E), Antitone (w ∘ σ) →
        ∀ I ∈ ℐ, ∑ e ∈ I, w e ≤ ∑ e ∈ greedyFinset ℐ σ, w e].TFAE := by
  tfae_have 1 ↔ 2 := exists_matroid_indep_iff_augment h0 hhered
  tfae_have 2 ↔ 3 := rado_edmonds_augment_iff_greedy h0 hhered; tfae_finish
end RadoEdmonds

/-! ### Non-vacuity and separation witnesses on `Fin 2` and `Fin 3` -/

section Witnesses
/-- Positive non-vacuity witness for Edmonds' polymatroid greedy theorem on `Fin 2`:
`uniformCapOneFinTwo` and `![3, 1]` yield a greedy vector in `P(f) ∩ B(f)` of optimal value `3`. -/
theorem exists_isPolymatroidFn_greedyVec_optimal_fin_two :
    ∃ (f : Finset (Fin 2) → ℤ) (w : Fin 2 → ℤ),
      IsPolymatroidFn f ∧ Antitone (w ∘ Equiv.refl (Fin 2)) ∧
      greedyVec f (Equiv.refl (Fin 2)) ∈ polymatroid f ∧
        greedyVec f (Equiv.refl (Fin 2)) ∈ basePolyhedron f ∧
      ∑ e : Fin 2, w e * greedyVec f (Equiv.refl (Fin 2)) e = 3 ∧
      ∀ x ∈ basePolyhedron f,
        ∑ e : Fin 2, w e * x e ≤ ∑ e : Fin 2, w e * greedyVec f (Equiv.refl (Fin 2)) e := by
  have hanti : Antitone ((![3, 1] : Fin 2 → ℤ) ∘ Equiv.refl (Fin 2)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hf := isPolymatroidFn_uniformCapOneFinTwo
  have hmem := hf.greedyVec_mem_polymatroid_and_basePolyhedron (Equiv.refl (Fin 2))
  exact ⟨uniformCapOneFinTwo, ![3, 1], hf, hanti, hmem.1, hmem.2, by decide,
    (edmonds_greedy_basePolyhedron hf.map_empty hf.submodular hanti).2⟩

/-- Non-matroid nonempty hereditary family `{∅, {0}, {1}, {2}, {1, 2}}` on `Fin 3`. -/
def nonMatroidFamilyFinThree : Set (Finset (Fin 3)) := {S | S = ∅ ∨ S = {0} ∨ S ⊆ {1, 2}}

/-- Definitional equality for `nonMatroidFamilyFinThree`. -/
theorem nonMatroidFamilyFinThree_def :
    nonMatroidFamilyFinThree = {S : Finset (Fin 3) | S = ∅ ∨ S = {0} ∨ S ⊆ {1, 2}} := rfl

/-- Membership characterization for `nonMatroidFamilyFinThree`. -/
@[simp, grind =] theorem mem_nonMatroidFamilyFinThree_iff {S : Finset (Fin 3)} :
    S ∈ nonMatroidFamilyFinThree ↔ S = ∅ ∨ S = {0} ∨ S ⊆ {1, 2} := Iff.rfl

private lemma hereditary_nonMatroidFamilyFinThree :
    ∀ ⦃A B : Finset (Fin 3)⦄, A ⊆ B → B ∈ nonMatroidFamilyFinThree →
      A ∈ nonMatroidFamilyFinThree := by
  intro A B hAB hB; rcases hB with rfl | rfl | hsub
  · exact Or.inl (Finset.subset_empty.mp hAB)
  · exact (Finset.subset_singleton_iff.mp hAB).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr (hAB.trans hsub))

/-- `nonMatroidFamilyFinThree` does not arise from any matroid on `Fin 3`. -/
theorem not_exists_matroid_nonMatroidFamilyFinThree :
    ¬ ∃ M : Matroid (Fin 3), ∀ S : Finset (Fin 3),
      M.Indep (S : Set (Fin 3)) ↔ S ∈ nonMatroidFamilyFinThree := by
  rw [exists_matroid_indep_iff_augment (Or.inl rfl) hereditary_nonMatroidFamilyFinThree]; intro haug
  obtain ⟨e, he, hins⟩ := haug (Or.inr (Or.inl rfl) : ({0} : Finset (Fin 3)) ∈ _)
    (Or.inr (Or.inr Finset.Subset.rfl) : ({1, 2} : Finset (Fin 3)) ∈ _) (by decide)
  fin_cases e <;> [exact absurd he (by decide);
    (rw [mem_nonMatroidFamilyFinThree_iff] at hins; exact absurd hins (by decide));
    (rw [mem_nonMatroidFamilyFinThree_iff] at hins; exact absurd hins (by decide))]

/-- Separation witness on `Fin 3`: greedy selection on `nonMatroidFamilyFinThree` gets `3 < 4`. -/
theorem exists_hereditary_not_greedy_optimal_fin_three :
    ∃ (ℐ : Set (Finset (Fin 3))) (w : Fin 3 → ℤ) (J : Finset (Fin 3)),
      ∅ ∈ ℐ ∧ (∀ ⦃A B : Finset (Fin 3)⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) ∧
      (∀ e, 0 ≤ w e) ∧ Antitone (w ∘ Equiv.refl (Fin 3)) ∧ J ∈ ℐ ∧
      ∑ e ∈ greedyFinset ℐ (Equiv.refl (Fin 3)), w e < ∑ e ∈ J, w e := by
  refine ⟨nonMatroidFamilyFinThree, ![3, 2, 2], {1, 2}, Or.inl rfl,
    hereditary_nonMatroidFamilyFinThree, fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    Or.inr (Or.inr Finset.Subset.rfl), ?_⟩
  have hg1 : greedyChain nonMatroidFamilyFinThree (Equiv.refl (Fin 3)) 1 = {0} := by
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, greedyChain_succ_of_mem]; · simp
    rw [show (0 : Fin 3).castSucc = 0 from rfl, greedyChain_zero]; exact Or.inr (Or.inl rfl)
  have hg2 : greedyChain nonMatroidFamilyFinThree (Equiv.refl (Fin 3)) 2 = {0} := by
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, greedyChain_succ_of_notMem]; · exact hg1
    rw [show (1 : Fin 3).castSucc = 1 from rfl, hg1, mem_nonMatroidFamilyFinThree_iff]; decide
  have hg3 : greedyFinset nonMatroidFamilyFinThree (Equiv.refl (Fin 3)) = {0} := by
    rw [greedyFinset_def, show Fin.last 3 = (2 : Fin 3).succ from rfl]
    rw [greedyChain_succ_of_notMem]; · exact hg2
    rw [show (2 : Fin 3).castSucc = 2 from rfl, hg2, mem_nonMatroidFamilyFinThree_iff]; decide
  rw [hg3]; decide
end Witnesses

end
