/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Regular.QuasiRegular.Matsumura

import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Colon Ideals of Powers of Weakly Quasi-Regular Sequences

For a commutative ring $R$ and a nonempty finite sequence $r = (r_1, \dots, r_n)$ generating
$I = (r_1, \dots, r_n) \subseteq R$, this module proves that whenever $r$ is weakly
$R$-quasi-regular (in particular, whenever $r$ is weakly $R$-regular), the colon ideal of any
positive power $I^{k+1}$ with respect to $I$ satisfies $(I^{k+1} :_R I) = I^k$.

More generally, over an $R$-module $M$ on which $r$ is weakly $M$-quasi-regular, if a single
generator $r_i$ multiplies $m \in M$ into $I^{k+1} M$, then $m \in I^k M$; hence
$\{m \in M \mid I m \subseteq I^{k+1} M\} = I^k M$ and $(I^{k+1} :_R r_i) = I^k$ for every
generator $r_i$. Specializing to $k = 1, 2$ and subideals $b \subseteq I^2$, $b \subseteq I^3$
yields $(I^2 :_R I) = I$, $(I^3 :_R I) = I^2$, $(b :_R I) \subseteq I$, and
$(b :_R I) \subseteq I^2$, together with tuple (`List.ofFn`) and `Ideal.span (Set.range _)`
variants and concrete `[Nontrivial]` witnesses over $\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and
$\mathbb{Z}/8\mathbb{Z}$.

## Main declarations

- `RingTheory.Sequence.IsWeaklyQuasiRegular.mem_ofList_pow_smul_top_of_getElem_smul_mem`,
  `RingTheory.Sequence.IsWeaklyQuasiRegular.mem_ofList_pow_smul_top_iff_forall_mem`,
  `RingTheory.Sequence.IsWeaklyRegular.mem_ofList_pow_smul_top_of_getElem_smul_mem`,
  `RingTheory.Sequence.IsWeaklyRegular.mem_ofList_pow_smul_top_iff_forall_mem`
- `Ideal.colon_singleton_ofList_pow_succ_of_isWeaklyQuasiRegular`,
  `Ideal.colon_ofList_pow_succ_of_isWeaklyQuasiRegular`,
  `Ideal.colon_ofList_pow_succ_of_isWeaklyRegular`,
  `Ideal.colon_sq_ofList_of_isWeaklyQuasiRegular`,
  `Ideal.colon_sq_ofList_of_isWeaklyRegular`,
  `Ideal.colon_pow_three_ofList_of_isWeaklyQuasiRegular`,
  `Ideal.colon_pow_three_ofList_of_isWeaklyRegular`
- `Ideal.colon_le_pow_of_le_pow_succ_of_isWeaklyQuasiRegular`,
  `Ideal.colon_le_pow_of_le_pow_succ_of_isWeaklyRegular`,
  `Ideal.colon_le_of_le_sq_of_ofList_of_isWeaklyQuasiRegular`,
  `Ideal.colon_le_of_le_sq_of_ofList`,
  `Ideal.colon_le_sq_of_le_pow_three_of_ofList_of_isWeaklyQuasiRegular`,
  `Ideal.colon_le_sq_of_le_pow_three_of_ofList`
- `Ideal.colon_ofList_ofFn_pow_succ_of_isWeaklyQuasiRegular`,
  `Ideal.colon_ofList_ofFn_pow_succ_of_isWeaklyRegular`,
  `Ideal.colon_sq_ofList_ofFn_of_isWeaklyQuasiRegular`,
  `Ideal.colon_sq_ofList_ofFn`,
  `Ideal.colon_pow_three_ofList_ofFn_of_isWeaklyQuasiRegular`,
  `Ideal.colon_pow_three_ofList_ofFn`,
  `Ideal.colon_le_of_le_sq_of_ofList_ofFn`,
  `Ideal.colon_le_sq_of_le_pow_three_of_ofList_ofFn`,
  `Ideal.colon_span_range_pow_succ_of_isWeaklyQuasiRegular`,
  `Ideal.colon_span_range_pow_succ_of_isWeaklyRegular`,
  `Ideal.colon_sq_span_range`,
  `Ideal.colon_pow_three_span_range`,
  `Ideal.colon_le_of_le_sq_of_span_range`,
  `Ideal.colon_le_sq_of_le_pow_three_of_span_range`
- `Ideal.colon_pow_succ_ofList_two_int`, `Ideal.colon_sq_ofList_two_int`,
  `Ideal.not_colon_pow_three_ofList_two_zmod_four`,
  `Ideal.not_colon_sq_ofList_four_zmod_eight`, `Ideal.not_colon_sq_ofList_nil_int`
-/

@[expose] public section

universe u v

/-! ### Module-level power colon reduction for weakly quasi-regular sequences -/

namespace RingTheory.Sequence

section ModuleColonPower

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private lemma mem_ofList_smul_top_of_getElem_smul_sum_mem
    {rs : List R} (hqr : IsWeaklyQuasiRegular M rs) (i : Fin rs.length) {j : ℕ}
    {w : {α : Fin rs.length →₀ ℕ // α.degree = j} → M}
    (hw : rs[i] • ∑ α, evalMonomial rs α.val • w α ∈
      (Ideal.ofList rs ^ (j + 2)) • (⊤ : Submodule R M)) :
    ∀ α, w α ∈ Ideal.ofList rs • (⊤ : Submodule R M) := by
  classical
  let emb_shift : {α : Fin rs.length →₀ ℕ // α.degree = j} ↪ (Fin rs.length →₀ ℕ) :=
    ⟨fun α ↦ α.val + Finsupp.single i 1, fun _ _ h12 ↦ Subtype.ext (add_right_cancel h12)⟩
  let mf : (Fin rs.length →₀ ℕ) →₀ M :=
    (Finsupp.equivFunOnFinite.symm w).embDomain emb_shift
  have hsupp : ∀ β ∈ mf.support, β.degree = j + 1 := fun β hβ ↦ by
    rw [Finsupp.support_embDomain, Finset.mem_map] at hβ
    obtain ⟨α, -, rfl⟩ := hβ
    change (α.val + Finsupp.single i 1).degree = j + 1
    rw [map_add, α.property, Finsupp.degree_single]
  have hsum_mf : mf.sum (fun β x ↦ evalMonomial rs β • x) =
      rs[i] • ∑ α, evalMonomial rs α.val • w α := by
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ ↦ smul_zero _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change evalMonomial rs (α.val + Finsupp.single i 1) • w α =
      rs[i] • (evalMonomial rs α.val • w α)
    rw [evalMonomial_add, evalMonomial_single, pow_one, mul_comm, mul_smul]
  intro α
  have happ : mf (emb_shift α) = w α := by simp [mf]
  have hdeg : (emb_shift α).degree = j + 1 := by
    change (α.val + Finsupp.single i 1).degree = j + 1
    rw [map_add, α.property, Finsupp.degree_single]
  exact happ ▸ isWeaklyQuasiRegular_def.mp hqr (j + 1) mf hsupp (hsum_mf ▸ hw) (emb_shift α) hdeg

/-- If `rs` is weakly `M`-quasi-regular and `rs[i] • m ∈ (Ideal.ofList rs ^ (k + 1)) • ⊤` for some
entry `rs[i]`, then `m ∈ (Ideal.ofList rs ^ k) • ⊤`. -/
theorem IsWeaklyQuasiRegular.mem_ofList_pow_smul_top_of_getElem_smul_mem
    {rs : List R} (hqr : IsWeaklyQuasiRegular M rs) (i : Fin rs.length) {k : ℕ} {m : M}
    (hm : rs[i] • m ∈ (Ideal.ofList rs ^ (k + 1)) • (⊤ : Submodule R M)) :
    m ∈ (Ideal.ofList rs ^ k) • (⊤ : Submodule R M) := by
  suffices h : ∀ j ≤ k, m ∈ (Ideal.ofList rs ^ j) • (⊤ : Submodule R M) from h k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  | succ j ih =>
    intro hjk
    obtain ⟨w, -, hw_eq⟩ := (mem_ofList_pow_smul_iff_exists_sum rs j ⊤ m).mp
      (ih (Nat.le_of_succ_le hjk))
    have hsmul : rs[i] • ∑ α : {α : Fin rs.length →₀ ℕ // α.degree = j},
        evalMonomial rs α.val • w α ∈ (Ideal.ofList rs ^ (j + 2)) • (⊤ : Submodule R M) := by
      rw [hw_eq]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) hm
    have hw_mem := mem_ofList_smul_top_of_getElem_smul_sum_mem hqr i hsmul
    have hnext := (mem_ofList_pow_smul_iff_exists_sum rs j _ m).mpr ⟨w, hw_mem, hw_eq⟩
    rwa [← mul_smul, ← pow_succ] at hnext

/-- If `rs` is a nonempty weakly `M`-quasi-regular sequence generating `I = Ideal.ofList rs`, then
an element `m : M` satisfies `r • m ∈ (I ^ (k + 1)) • ⊤` for all `r ∈ I` if and only if
`m ∈ (I ^ k) • ⊤`. -/
theorem IsWeaklyQuasiRegular.mem_ofList_pow_smul_top_iff_forall_mem
    {rs : List R} (hne : rs ≠ []) (hqr : IsWeaklyQuasiRegular M rs) (k : ℕ) (m : M) :
    (∀ r ∈ Ideal.ofList rs, r • m ∈ (Ideal.ofList rs ^ (k + 1)) • (⊤ : Submodule R M)) ↔
      m ∈ (Ideal.ofList rs ^ k) • (⊤ : Submodule R M) := by
  refine ⟨fun hm ↦ ?_, fun hm r hr ↦ ?_⟩
  · let i₀ : Fin rs.length := ⟨0, List.length_pos_of_ne_nil hne⟩
    exact hqr.mem_ofList_pow_smul_top_of_getElem_smul_mem i₀
      (hm rs[i₀] (Ideal.subset_span (List.getElem_mem _)))
  · have hmul : r • m ∈ Ideal.ofList rs • ((Ideal.ofList rs ^ k) • (⊤ : Submodule R M)) :=
      Submodule.smul_mem_smul hr hm
    rwa [← mul_smul, ← pow_succ'] at hmul

/-- If `rs` is weakly `M`-regular and `rs[i] • m ∈ (Ideal.ofList rs ^ (k + 1)) • ⊤` for some
entry `rs[i]`, then `m ∈ (Ideal.ofList rs ^ k) • ⊤`. -/
theorem IsWeaklyRegular.mem_ofList_pow_smul_top_of_getElem_smul_mem
    {rs : List R} (hreg : IsWeaklyRegular M rs) (i : Fin rs.length) {k : ℕ} {m : M}
    (hm : rs[i] • m ∈ (Ideal.ofList rs ^ (k + 1)) • (⊤ : Submodule R M)) :
    m ∈ (Ideal.ofList rs ^ k) • (⊤ : Submodule R M) :=
  hreg.isWeaklyQuasiRegular.mem_ofList_pow_smul_top_of_getElem_smul_mem i hm

/-- If `rs` is a nonempty weakly `M`-regular sequence generating `I = Ideal.ofList rs`, then an
element `m : M` satisfies `r • m ∈ (I ^ (k + 1)) • ⊤` for all `r ∈ I` if and only if
`m ∈ (I ^ k) • ⊤`. -/
theorem IsWeaklyRegular.mem_ofList_pow_smul_top_iff_forall_mem
    {rs : List R} (hne : rs ≠ []) (hreg : IsWeaklyRegular M rs) (k : ℕ) (m : M) :
    (∀ r ∈ Ideal.ofList rs, r • m ∈ (Ideal.ofList rs ^ (k + 1)) • (⊤ : Submodule R M)) ↔
      m ∈ (Ideal.ofList rs ^ k) • (⊤ : Submodule R M) :=
  hreg.isWeaklyQuasiRegular.mem_ofList_pow_smul_top_iff_forall_mem hne k m

end ModuleColonPower

end RingTheory.Sequence

/-! ### Ideal colon-power identities and subideal colon bounds -/

namespace Ideal

section ColonPower

variable {R : Type u} [CommRing R]

/-- For a weakly `R`-quasi-regular sequence `rs` generating `I = Ideal.ofList rs` and any entry
`rs[i]`, the singleton colon ideal satisfies `(I ^ (k + 1)).colon {rs[i]} = I ^ k`. -/
theorem colon_singleton_ofList_pow_succ_of_isWeaklyQuasiRegular {rs : List R}
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R rs) (i : Fin rs.length) (k : ℕ) :
    (Ideal.ofList rs ^ (k + 1)).colon {rs[i]} = Ideal.ofList rs ^ k := by
  refine le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hr
    have hr' : rs[i] • r ∈ (Ideal.ofList rs ^ (k + 1)) • (⊤ : Submodule R R) := by
      rwa [Ideal.smul_eq_mul, Ideal.mul_top]
    have hmem := hqr.mem_ofList_pow_smul_top_of_getElem_smul_mem i hr'
    rwa [Ideal.smul_eq_mul, Ideal.mul_top] at hmem
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_succ]
    exact Ideal.mul_mem_mul hr (Ideal.subset_span (List.getElem_mem _))

/-- For any nonempty weakly `R`-quasi-regular sequence `rs` generating `I = Ideal.ofList rs` and
any `k : ℕ`, `(I ^ (k + 1)).colon I = I ^ k`. -/
theorem colon_ofList_pow_succ_of_isWeaklyQuasiRegular {rs : List R} (hne : rs ≠ [])
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R rs) (k : ℕ) :
    (Ideal.ofList rs ^ (k + 1)).colon (Ideal.ofList rs) = Ideal.ofList rs ^ k := by
  refine le_antisymm ?_ (fun r hr ↦ Submodule.mem_colon.mpr fun s hs ↦ ?_)
  · let i₀ : Fin rs.length := ⟨0, List.length_pos_of_ne_nil hne⟩
    refine (Submodule.colon_mono (S₁ := {rs[i₀]}) le_rfl
      (Set.singleton_subset_iff.mpr (Ideal.subset_span (List.getElem_mem _)))).trans_eq ?_
    exact colon_singleton_ofList_pow_succ_of_isWeaklyQuasiRegular hqr i₀ k
  · rw [smul_eq_mul, pow_succ]
    exact Ideal.mul_mem_mul hr hs

/-- For any nonempty weakly `R`-regular sequence `rs` generating `I = Ideal.ofList rs` and any
`k : ℕ`, `(I ^ (k + 1)).colon I = I ^ k`. -/
theorem colon_ofList_pow_succ_of_isWeaklyRegular {rs : List R} (hne : rs ≠ [])
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) (k : ℕ) :
    (Ideal.ofList rs ^ (k + 1)).colon (Ideal.ofList rs) = Ideal.ofList rs ^ k :=
  colon_ofList_pow_succ_of_isWeaklyQuasiRegular hne hreg.isWeaklyQuasiRegular k

/-- For any nonempty weakly `R`-quasi-regular sequence `rs` generating `I = Ideal.ofList rs`,
`(I ^ 2).colon I = I`. -/
theorem colon_sq_ofList_of_isWeaklyQuasiRegular {rs : List R} (hne : rs ≠ [])
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R rs) :
    (Ideal.ofList rs ^ 2).colon (Ideal.ofList rs) = Ideal.ofList rs := by
  simpa only [pow_one] using colon_ofList_pow_succ_of_isWeaklyQuasiRegular hne hqr 1

/-- For any nonempty weakly `R`-regular sequence `rs` generating `I = Ideal.ofList rs`,
`(I ^ 2).colon I = I`. -/
theorem colon_sq_ofList_of_isWeaklyRegular {rs : List R} (hne : rs ≠ [])
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) :
    (Ideal.ofList rs ^ 2).colon (Ideal.ofList rs) = Ideal.ofList rs :=
  colon_sq_ofList_of_isWeaklyQuasiRegular hne hreg.isWeaklyQuasiRegular

/-- For any nonempty weakly `R`-quasi-regular sequence `rs` generating `I = Ideal.ofList rs`,
`(I ^ 3).colon I = I ^ 2`. -/
theorem colon_pow_three_ofList_of_isWeaklyQuasiRegular {rs : List R} (hne : rs ≠ [])
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R rs) :
    (Ideal.ofList rs ^ 3).colon (Ideal.ofList rs) = Ideal.ofList rs ^ 2 :=
  colon_ofList_pow_succ_of_isWeaklyQuasiRegular hne hqr 2

/-- For any nonempty weakly `R`-regular sequence `rs` generating `I = Ideal.ofList rs`,
`(I ^ 3).colon I = I ^ 2`. -/
theorem colon_pow_three_ofList_of_isWeaklyRegular {rs : List R} (hne : rs ≠ [])
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) :
    (Ideal.ofList rs ^ 3).colon (Ideal.ofList rs) = Ideal.ofList rs ^ 2 :=
  colon_pow_three_ofList_of_isWeaklyQuasiRegular hne hreg.isWeaklyQuasiRegular

/-- If `rs` is nonempty and weakly `R`-quasi-regular with `I = Ideal.ofList rs` and
`b ≤ I ^ (k + 1)`, then `b.colon I ≤ I ^ k`. -/
theorem colon_le_pow_of_le_pow_succ_of_isWeaklyQuasiRegular {rs : List R} (hne : rs ≠ [])
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R rs) {k : ℕ} {b : Ideal R}
    (hb : b ≤ Ideal.ofList rs ^ (k + 1)) :
    b.colon (Ideal.ofList rs) ≤ Ideal.ofList rs ^ k :=
  (Submodule.colon_mono hb Set.Subset.rfl).trans_eq
    (colon_ofList_pow_succ_of_isWeaklyQuasiRegular hne hqr k)

/-- If `rs` is nonempty and weakly `R`-regular with `I = Ideal.ofList rs` and `b ≤ I ^ (k + 1)`,
then `b.colon I ≤ I ^ k`. -/
theorem colon_le_pow_of_le_pow_succ_of_isWeaklyRegular {rs : List R} (hne : rs ≠ [])
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) {k : ℕ} {b : Ideal R}
    (hb : b ≤ Ideal.ofList rs ^ (k + 1)) :
    b.colon (Ideal.ofList rs) ≤ Ideal.ofList rs ^ k :=
  colon_le_pow_of_le_pow_succ_of_isWeaklyQuasiRegular hne hreg.isWeaklyQuasiRegular hb

/-- If `rs` is nonempty and weakly `R`-quasi-regular with `I = Ideal.ofList rs` and `b ≤ I ^ 2`,
then `b.colon I ≤ I`. -/
theorem colon_le_of_le_sq_of_ofList_of_isWeaklyQuasiRegular {rs : List R} (hne : rs ≠ [])
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R rs) {b : Ideal R}
    (hb : b ≤ Ideal.ofList rs ^ 2) :
    b.colon (Ideal.ofList rs) ≤ Ideal.ofList rs :=
  (Submodule.colon_mono hb Set.Subset.rfl).trans_eq
    (colon_sq_ofList_of_isWeaklyQuasiRegular hne hqr)

/-- If `rs` is nonempty and weakly `R`-regular with `I = Ideal.ofList rs` and `b ≤ I ^ 2`, then
`b.colon I ≤ I`. -/
theorem colon_le_of_le_sq_of_ofList {rs : List R} (hne : rs ≠ [])
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) {b : Ideal R}
    (hb : b ≤ Ideal.ofList rs ^ 2) :
    b.colon (Ideal.ofList rs) ≤ Ideal.ofList rs :=
  colon_le_of_le_sq_of_ofList_of_isWeaklyQuasiRegular hne hreg.isWeaklyQuasiRegular hb

/-- If `rs` is nonempty and weakly `R`-quasi-regular with `I = Ideal.ofList rs` and `b ≤ I ^ 3`,
then `b.colon I ≤ I ^ 2`. -/
theorem colon_le_sq_of_le_pow_three_of_ofList_of_isWeaklyQuasiRegular {rs : List R}
    (hne : rs ≠ []) (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R rs) {b : Ideal R}
    (hb : b ≤ Ideal.ofList rs ^ 3) :
    b.colon (Ideal.ofList rs) ≤ Ideal.ofList rs ^ 2 :=
  (Submodule.colon_mono hb Set.Subset.rfl).trans_eq
    (colon_pow_three_ofList_of_isWeaklyQuasiRegular hne hqr)

/-- If `rs` is nonempty and weakly `R`-regular with `I = Ideal.ofList rs` and `b ≤ I ^ 3`, then
`b.colon I ≤ I ^ 2`. -/
theorem colon_le_sq_of_le_pow_three_of_ofList {rs : List R} (hne : rs ≠ [])
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) {b : Ideal R}
    (hb : b ≤ Ideal.ofList rs ^ 3) :
    b.colon (Ideal.ofList rs) ≤ Ideal.ofList rs ^ 2 :=
  colon_le_sq_of_le_pow_three_of_ofList_of_isWeaklyQuasiRegular hne hreg.isWeaklyQuasiRegular hb

end ColonPower

/-! ### Tuple `List.ofFn` and `Ideal.span (Set.range _)` specializations -/

section TupleColonPower

private lemma ofFn_ne_nil_of_ne_zero {α : Type*} {n : ℕ} (hn : n ≠ 0) (x : Fin n → α) :
    List.ofFn x ≠ [] :=
  fun h ↦ hn (by simpa only [List.length_ofFn, List.length_nil] using congrArg List.length h)

variable {R : Type u} [CommRing R]

/-- For a nonempty (`n ≠ 0`) weakly `R`-quasi-regular tuple `x : Fin n → R` generating
`I = Ideal.ofList (List.ofFn x)` and any `k : ℕ`, `(I ^ (k + 1)).colon I = I ^ k`. -/
theorem colon_ofList_ofFn_pow_succ_of_isWeaklyQuasiRegular {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R (List.ofFn x)) (k : ℕ) :
    (Ideal.ofList (List.ofFn x) ^ (k + 1)).colon (Ideal.ofList (List.ofFn x)) =
      Ideal.ofList (List.ofFn x) ^ k :=
  colon_ofList_pow_succ_of_isWeaklyQuasiRegular (ofFn_ne_nil_of_ne_zero hn x) hqr k

/-- For a nonempty (`n ≠ 0`) weakly `R`-regular tuple `x : Fin n → R` generating
`I = Ideal.ofList (List.ofFn x)` and any `k : ℕ`, `(I ^ (k + 1)).colon I = I ^ k`. -/
theorem colon_ofList_ofFn_pow_succ_of_isWeaklyRegular {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) (k : ℕ) :
    (Ideal.ofList (List.ofFn x) ^ (k + 1)).colon (Ideal.ofList (List.ofFn x)) =
      Ideal.ofList (List.ofFn x) ^ k :=
  colon_ofList_pow_succ_of_isWeaklyRegular (ofFn_ne_nil_of_ne_zero hn x) hreg k

/-- For a nonempty (`n ≠ 0`) weakly `R`-quasi-regular tuple `x : Fin n → R` generating
`I = Ideal.ofList (List.ofFn x)`, `(I ^ 2).colon I = I`. -/
theorem colon_sq_ofList_ofFn_of_isWeaklyQuasiRegular {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R (List.ofFn x)) :
    (Ideal.ofList (List.ofFn x) ^ 2).colon (Ideal.ofList (List.ofFn x)) =
      Ideal.ofList (List.ofFn x) :=
  colon_sq_ofList_of_isWeaklyQuasiRegular (ofFn_ne_nil_of_ne_zero hn x) hqr

/-- For a nonempty (`n ≠ 0`) weakly `R`-regular tuple `x : Fin n → R` generating
`I = Ideal.ofList (List.ofFn x)`, `(I ^ 2).colon I = I`. -/
theorem colon_sq_ofList_ofFn {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    (Ideal.ofList (List.ofFn x) ^ 2).colon (Ideal.ofList (List.ofFn x)) =
      Ideal.ofList (List.ofFn x) :=
  colon_sq_ofList_of_isWeaklyRegular (ofFn_ne_nil_of_ne_zero hn x) hreg

/-- For a nonempty (`n ≠ 0`) weakly `R`-quasi-regular tuple `x : Fin n → R` generating
`I = Ideal.ofList (List.ofFn x)`, `(I ^ 3).colon I = I ^ 2`. -/
theorem colon_pow_three_ofList_ofFn_of_isWeaklyQuasiRegular {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R (List.ofFn x)) :
    (Ideal.ofList (List.ofFn x) ^ 3).colon (Ideal.ofList (List.ofFn x)) =
      Ideal.ofList (List.ofFn x) ^ 2 :=
  colon_pow_three_ofList_of_isWeaklyQuasiRegular (ofFn_ne_nil_of_ne_zero hn x) hqr

/-- For a nonempty (`n ≠ 0`) weakly `R`-regular tuple `x : Fin n → R` generating
`I = Ideal.ofList (List.ofFn x)`, `(I ^ 3).colon I = I ^ 2`. -/
theorem colon_pow_three_ofList_ofFn {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    (Ideal.ofList (List.ofFn x) ^ 3).colon (Ideal.ofList (List.ofFn x)) =
      Ideal.ofList (List.ofFn x) ^ 2 :=
  colon_pow_three_ofList_of_isWeaklyRegular (ofFn_ne_nil_of_ne_zero hn x) hreg

/-- If `x : Fin n → R` is a nonempty (`n ≠ 0`) weakly `R`-regular tuple generating
`I = Ideal.ofList (List.ofFn x)` and `b ≤ I ^ 2`, then `b.colon I ≤ I`. -/
theorem colon_le_of_le_sq_of_ofList_ofFn {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) {b : Ideal R}
    (hb : b ≤ Ideal.ofList (List.ofFn x) ^ 2) :
    b.colon (Ideal.ofList (List.ofFn x)) ≤ Ideal.ofList (List.ofFn x) :=
  colon_le_of_le_sq_of_ofList (ofFn_ne_nil_of_ne_zero hn x) hreg hb

/-- If `x : Fin n → R` is a nonempty (`n ≠ 0`) weakly `R`-regular tuple generating
`I = Ideal.ofList (List.ofFn x)` and `b ≤ I ^ 3`, then `b.colon I ≤ I ^ 2`. -/
theorem colon_le_sq_of_le_pow_three_of_ofList_ofFn {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) {b : Ideal R}
    (hb : b ≤ Ideal.ofList (List.ofFn x) ^ 3) :
    b.colon (Ideal.ofList (List.ofFn x)) ≤ Ideal.ofList (List.ofFn x) ^ 2 :=
  colon_le_sq_of_le_pow_three_of_ofList (ofFn_ne_nil_of_ne_zero hn x) hreg hb

/-- For a nonempty (`n ≠ 0`) weakly `R`-quasi-regular tuple `x : Fin n → R` generating
`I = Ideal.span (Set.range x)` and any `k : ℕ`, `(I ^ (k + 1)).colon I = I ^ k`. -/
theorem colon_span_range_pow_succ_of_isWeaklyQuasiRegular {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hqr : RingTheory.Sequence.IsWeaklyQuasiRegular R (List.ofFn x)) (k : ℕ) :
    (Ideal.span (Set.range x) ^ (k + 1)).colon (Ideal.span (Set.range x)) =
      Ideal.span (Set.range x) ^ k := by
  simpa only [Ideal.ofList_ofFn] using
    colon_ofList_ofFn_pow_succ_of_isWeaklyQuasiRegular hn hqr k

/-- For a nonempty (`n ≠ 0`) weakly `R`-regular tuple `x : Fin n → R` generating
`I = Ideal.span (Set.range x)` and any `k : ℕ`, `(I ^ (k + 1)).colon I = I ^ k`. -/
theorem colon_span_range_pow_succ_of_isWeaklyRegular {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) (k : ℕ) :
    (Ideal.span (Set.range x) ^ (k + 1)).colon (Ideal.span (Set.range x)) =
      Ideal.span (Set.range x) ^ k :=
  colon_span_range_pow_succ_of_isWeaklyQuasiRegular hn hreg.isWeaklyQuasiRegular k

/-- For a nonempty (`n ≠ 0`) weakly `R`-regular tuple `x : Fin n → R` generating
`I = Ideal.span (Set.range x)`, `(I ^ 2).colon I = I`. -/
theorem colon_sq_span_range {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    (Ideal.span (Set.range x) ^ 2).colon (Ideal.span (Set.range x)) =
      Ideal.span (Set.range x) := by
  simpa only [Ideal.ofList_ofFn] using colon_sq_ofList_ofFn hn hreg

/-- For a nonempty (`n ≠ 0`) weakly `R`-regular tuple `x : Fin n → R` generating
`I = Ideal.span (Set.range x)`, `(I ^ 3).colon I = I ^ 2`. -/
theorem colon_pow_three_span_range {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    (Ideal.span (Set.range x) ^ 3).colon (Ideal.span (Set.range x)) =
      Ideal.span (Set.range x) ^ 2 := by
  simpa only [Ideal.ofList_ofFn] using colon_pow_three_ofList_ofFn hn hreg

/-- If `x : Fin n → R` is a nonempty (`n ≠ 0`) weakly `R`-regular tuple generating
`I = Ideal.span (Set.range x)` and `b ≤ I ^ 2`, then `b.colon I ≤ I`. -/
theorem colon_le_of_le_sq_of_span_range {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) {b : Ideal R}
    (hb : b ≤ Ideal.span (Set.range x) ^ 2) :
    b.colon (Ideal.span (Set.range x)) ≤ Ideal.span (Set.range x) := by
  rw [← Ideal.ofList_ofFn x] at hb ⊢
  exact colon_le_of_le_sq_of_ofList_ofFn hn hreg hb

/-- If `x : Fin n → R` is a nonempty (`n ≠ 0`) weakly `R`-regular tuple generating
`I = Ideal.span (Set.range x)` and `b ≤ I ^ 3`, then `b.colon I ≤ I ^ 2`. -/
theorem colon_le_sq_of_le_pow_three_of_span_range {n : ℕ} {x : Fin n → R} (hn : n ≠ 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) {b : Ideal R}
    (hb : b ≤ Ideal.span (Set.range x) ^ 3) :
    b.colon (Ideal.span (Set.range x)) ≤ Ideal.span (Set.range x) ^ 2 := by
  rw [← Ideal.ofList_ofFn x] at hb ⊢
  exact colon_le_sq_of_le_pow_three_of_ofList_ofFn hn hreg hb

end TupleColonPower

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section ColonPowerWitnesses

/-- Positive `[Nontrivial]` witness: over `ℤ` with `rs = [(2 : ℤ)]`,
`((Ideal.ofList [(2 : ℤ)]) ^ (k + 1)).colon (Ideal.ofList [(2 : ℤ)]) = Ideal.ofList [(2 : ℤ)] ^ k`
for all `k : ℕ`. -/
theorem colon_pow_succ_ofList_two_int (k : ℕ) :
    (Ideal.ofList [(2 : ℤ)] ^ (k + 1)).colon (Ideal.ofList [(2 : ℤ)]) =
      Ideal.ofList [(2 : ℤ)] ^ k := by
  have hreg : RingTheory.Sequence.IsWeaklyRegular ℤ [(2 : ℤ)] :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff ℤ (2 : ℤ)).mpr
      fun _ _ hxy ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy
  exact colon_ofList_pow_succ_of_isWeaklyRegular (List.cons_ne_nil _ _) hreg k

/-- Positive `[Nontrivial]` witness: over `ℤ` with `rs = [(2 : ℤ)]`,
`(Ideal.ofList [(2 : ℤ)] ^ 2).colon (Ideal.ofList [(2 : ℤ)]) = Ideal.ofList [(2 : ℤ)]`. -/
theorem colon_sq_ofList_two_int :
    (Ideal.ofList [(2 : ℤ)] ^ 2).colon (Ideal.ofList [(2 : ℤ)]) = Ideal.ofList [(2 : ℤ)] := by
  simpa only [pow_one] using colon_pow_succ_ofList_two_int 1

/-- Negative `[Nontrivial]` witness over `ZMod 4`: for `rs = [(2 : ZMod 4)]` (which is not weakly
quasi-regular in degree `2`), `(I ^ 3).colon I ≠ I ^ 2`, since `2 ∈ (I ^ 3).colon I` while
`I ^ 2 = ⊥`. -/
theorem not_colon_pow_three_ofList_two_zmod_four :
    ((Ideal.ofList [(2 : ZMod 4)] ^ 3).colon (Ideal.ofList [(2 : ZMod 4)])) ≠
      Ideal.ofList [(2 : ZMod 4)] ^ 2 := by
  intro heq
  have hsq : Ideal.ofList [(2 : ZMod 4)] ^ 2 = ⊥ := by
    rw [Ideal.ofList_singleton, Ideal.span_singleton_pow,
      show (2 : ZMod 4) ^ 2 = 0 by decide, Ideal.span_singleton_zero]
  have h2_mem : (2 : ZMod 4) ∈
      (Ideal.ofList [(2 : ZMod 4)] ^ 3).colon (Ideal.ofList [(2 : ZMod 4)]) := by
    rw [Submodule.mem_colon]
    intro s hs
    rw [SetLike.mem_coe, Ideal.ofList_singleton, Ideal.mem_span_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    have hzero : (2 : ZMod 4) • ((2 : ZMod 4) * c) = 0 := by
      rw [smul_eq_mul, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]
    rw [hzero]
    exact Submodule.zero_mem _
  have h2_in_sq : (2 : ZMod 4) ∈ Ideal.ofList [(2 : ZMod 4)] ^ 2 := heq ▸ h2_mem
  rw [hsq, Submodule.mem_bot] at h2_in_sq
  exact absurd h2_in_sq (by decide)

/-- Negative `[Nontrivial]` witness over `ZMod 8` for `k = 1`: for `rs = [(4 : ZMod 8)]`,
`(I ^ 2).colon I ≠ I`, since `2 ∈ (I ^ 2).colon I` while `2 ∉ I`. -/
theorem not_colon_sq_ofList_four_zmod_eight :
    ((Ideal.ofList [(4 : ZMod 8)] ^ 2).colon (Ideal.ofList [(4 : ZMod 8)])) ≠
      Ideal.ofList [(4 : ZMod 8)] := by
  intro heq
  have hsq : Ideal.ofList [(4 : ZMod 8)] ^ 2 = ⊥ := by
    rw [Ideal.ofList_singleton, Ideal.span_singleton_pow,
      show (4 : ZMod 8) ^ 2 = 0 by decide, Ideal.span_singleton_zero]
  have h2_mem : (2 : ZMod 8) ∈
      (Ideal.ofList [(4 : ZMod 8)] ^ 2).colon (Ideal.ofList [(4 : ZMod 8)]) := by
    rw [Submodule.mem_colon]
    intro s hs
    rw [SetLike.mem_coe, Ideal.ofList_singleton, Ideal.mem_span_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    have hzero : (2 : ZMod 8) • ((4 : ZMod 8) * c) = 0 := by
      rw [smul_eq_mul, ← mul_assoc, show (2 : ZMod 8) * 4 = 0 by decide, zero_mul]
    rw [hzero, hsq]
    exact Submodule.zero_mem _
  have h2_in_I : (2 : ZMod 8) ∈ Ideal.ofList [(4 : ZMod 8)] := heq ▸ h2_mem
  rw [Ideal.ofList_singleton, Ideal.mem_span_singleton] at h2_in_I
  have hnot : ¬ ∃ c : ZMod 8, (2 : ZMod 8) = 4 * c := by decide
  exact hnot h2_in_I

/-- Hypothesis-sharpness witness over `ℤ`: the empty sequence `[]` is `ℤ`-regular, yet
`(Ideal.ofList [] ^ 2).colon (Ideal.ofList []) = ⊤ ≠ ⊥ = Ideal.ofList []`, showing that the
nonemptiness hypothesis `rs ≠ []` is essential for `k ≥ 1`. -/
theorem not_colon_sq_ofList_nil_int :
    ((Ideal.ofList ([] : List ℤ) ^ 2).colon (Ideal.ofList ([] : List ℤ))) ≠
      Ideal.ofList ([] : List ℤ) := by
  rw [Ideal.ofList_nil, Submodule.bot_coe, Submodule.colon_singleton_zero]
  exact top_ne_bot

end ColonPowerWitnesses

end Ideal
