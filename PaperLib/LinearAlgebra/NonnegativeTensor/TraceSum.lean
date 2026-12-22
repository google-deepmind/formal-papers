module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Determinant
public import PaperLib.LinearAlgebra.NonnegativeTensor.Inverse
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Hypermatrix Spectral Moments, Shao–Qi–Hu Trace Sums, and Standard-Axiom Base Cases

Develops algebraic and `r`-th root orbit multiplicities, spectral moments, multi-arc closed walk
counts, ordered and basis-free Shao–Qi–Hu combinatorial trace sums, Vandermonde power-sum
uniqueness, and unconditional base cases and `d = 0` sharpness witnesses (under standard Lean
axioms) for order-`r` hypermatrices `Hypermatrix r V R`:

1. **Rooted multi-indices, `ofMatrix` compatibility, multiplicities, and spectral moments**:
   `Hypermatrix.rootedIdx`, reindexing and eigenpair lemmas for `Hypermatrix.ofMatrix`, algebraic
   multiplicity `Hypermatrix.algMultiplicity`, `r`-th root orbit multiplicity
   `Hypermatrix.orbitMultiplicity`, spectral moment `Hypermatrix.spectralMoment`, and splitting
   `Hypermatrix.splits_charpoly`.
2. **Shao–Qi–Hu multi-digraph closed walk counts and trace sums**:
   vertex-sequence Eulerian walk counts `Hypermatrix.multiArcClosedWalkCount`, ordered tuple
   families `Hypermatrix.OrderedTupleFamily` (`Hypermatrix.orderedShaoQiHuSum`) matching
   Shao–Qi–Hu (2015) eq. (3.5), basis-free root-grouped tuple families
   `Hypermatrix.RootedTupleFamily` (`Hypermatrix.shaoQiHuTraceSum`), and exact reindexing
   invariance `Hypermatrix.shaoQiHuTraceSum_eq_orderedShaoQiHuSum`.
3. **Vandermonde uniqueness, order-`2` and singleton base cases, and `d = 0` sharpness**:
   `Finset.eq_of_forall_sum_mul_pow_eq`,
   `Polynomial.eq_of_monic_of_natDegree_eq_of_sum_roots_pow_eq`, order-`2` matrix agreement
   (`Hypermatrix.charpoly_ofMatrix`, `Hypermatrix.algMultiplicity_ofMatrix`,
   `Hypermatrix.spectralMoment_ofMatrix`), singleton index identities (`[Unique V]`:
   `Hypermatrix.charpoly_of_unique`, `Hypermatrix.isRoot_charpoly_iff_isEigenvalue_of_unique`,
   `Hypermatrix.spectralMoment_of_unique`,
   `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum_of_unique`), and `d = 0` sharpness witnesses
   (`Hypermatrix.spectralMoment_ofMatrix_zero_ne_shaoQiHuTraceSum`,
   `Hypermatrix.spectralMoment_zero_ne_shaoQiHuTraceSum_of_unique`).

## Main declarations

* `Hypermatrix.rootedIdx`, `Hypermatrix.reindex_ofMatrix`, `Hypermatrix.isEigenvector_ofMatrix_iff`,
  `Hypermatrix.isEigenvalue_ofMatrix_iff`.
* `Hypermatrix.algMultiplicity`, `Hypermatrix.orbitMultiplicity`, `Hypermatrix.spectralMoment`,
  `Hypermatrix.splits_charpoly`.
* `Hypermatrix.multiArcClosedWalkCount`, `Hypermatrix.OrderedTupleFamily`,
  `Hypermatrix.orderedShaoQiHuSum`, `Hypermatrix.RootedTupleFamily`,
  `Hypermatrix.shaoQiHuTraceSum`, `Hypermatrix.shaoQiHuTraceSum_reindex`,
  `Hypermatrix.shaoQiHuTraceSum_fin_eq_orderedShaoQiHuSum`,
  `Hypermatrix.shaoQiHuTraceSum_eq_orderedShaoQiHuSum`, `Hypermatrix.orderedShaoQiHuSum_zero`,
  `Hypermatrix.shaoQiHuTraceSum_zero`.
* `Finset.eq_of_forall_sum_mul_pow_eq`,
  `Polynomial.eq_of_monic_of_natDegree_eq_of_sum_roots_pow_eq`.
* `Hypermatrix.charpoly_ofMatrix`, `Hypermatrix.algMultiplicity_ofMatrix`,
  `Hypermatrix.spectralMoment_ofMatrix`, `Hypermatrix.charpoly_of_unique`,
  `Hypermatrix.isRoot_charpoly_iff_isEigenvalue_of_unique`, `Hypermatrix.spectralMoment_of_unique`,
  `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum_of_unique`,
  `Hypermatrix.spectralMoment_ofMatrix_zero_ne_shaoQiHuTraceSum`,
  `Hypermatrix.spectralMoment_zero_ne_shaoQiHuTraceSum_of_unique`.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix Polynomial

/-! ### Section 1: Vandermonde weighted power-sum and monic polynomial uniqueness -/

/-- **Shifted Vandermonde uniqueness on a finite set of nonzero elements**: over an integral domain
`R`, if `0 ∉ S` and two weight functions `u v : R → R` have identical weighted power sums
`∑ s ∈ S, u s * s ^ d = ∑ s ∈ S, v s * s ^ d` for `1 ≤ d ≤ #S`, then `u s = v s` for all `s ∈ S`. -/
theorem Finset.eq_of_forall_sum_mul_pow_eq {R : Type*} [CommRing R] [IsDomain R]
    {S : Finset R} (hS0 : (0 : R) ∉ S) {u v : R → R}
    (hpow : ∀ d : ℕ, 1 ≤ d → d ≤ #S → ∑ s ∈ S, u s * s ^ d = ∑ s ∈ S, v s * s ^ d) :
    ∀ s ∈ S, u s = v s := by
  let e : Fin #S ≃ S := S.equivFin.symm
  let f : Fin #S → R := fun j ↦ (e j).val
  have hf_inj : Function.Injective f := fun i j hij ↦ e.injective (Subtype.ext hij)
  let w : Fin #S → R := fun j ↦ (u (f j) - v (f j)) * f j
  have hw0 : w = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj fun i ↦ ?_
    have hsum : ∑ j : Fin #S, w j * f j ^ i.val =
        (∑ s ∈ S, u s * s ^ (i.val + 1)) - ∑ s ∈ S, v s * s ^ (i.val + 1) := by
      rw [← Finset.sum_sub_distrib, ← S.sum_attach, ← Finset.univ_eq_attach,
        ← e.sum_comp (fun s : S ↦ u s.val * s.val ^ (i.val + 1) - v s.val * s.val ^ (i.val + 1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, f, pow_succ', sub_mul]; ring
    rw [hsum, hpow (i.val + 1) (Nat.succ_pos _) i.isLt, sub_self]
  intro s hs
  let j : Fin #S := e.symm ⟨s, hs⟩
  have hfj : f j = s := by simp [f, j]
  have hs0 : s ≠ 0 := fun h0 ↦ hS0 (h0 ▸ hs)
  have hj0 : (u s - v s) * s = 0 := by simpa [w, hfj] using congrFun hw0 j
  exact sub_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_right hs0)

namespace Polynomial

/-- **Vandermonde power-sum uniqueness of monic `ℂ[X]` polynomials**: if `P Q : ℂ[X]` are `Monic`
of equal degree `P.natDegree = Q.natDegree` and have equal positive root power sums
`(P.roots.map (· ^ d)).sum = (Q.roots.map (· ^ d)).sum` for all `d ≥ 1`, then `P = Q`. -/
theorem eq_of_monic_of_natDegree_eq_of_sum_roots_pow_eq {P Q : ℂ[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdeg : P.natDegree = Q.natDegree)
    (hpow : ∀ d : ℕ, 1 ≤ d → (P.roots.map (· ^ d)).sum = (Q.roots.map (· ^ d)).sum) :
    P = Q := by
  classical
  let S : Finset ℂ := (P.roots.toFinset ∪ Q.roots.toFinset).erase 0
  have hS0 : (0 : ℂ) ∉ S := by simp [S]
  have hS_pow : ∀ R : ℂ[X], R ≠ 0 → ∀ d : ℕ, 1 ≤ d → R.roots.toFinset.erase 0 ⊆ S →
      (R.roots.map (· ^ d)).sum = ∑ μ ∈ S, (R.rootMultiplicity μ : ℂ) * μ ^ d := by
    intro R hR0 d hd hsub
    rw [Finset.sum_multiset_map_count]
    have h1 : (∑ x ∈ R.roots.toFinset, Multiset.count x R.roots • x ^ d) =
        ∑ x ∈ R.roots.toFinset.erase 0, (R.rootMultiplicity x : ℂ) * x ^ d := by
      rw [← Finset.sum_subset (Finset.erase_subset 0 _)]
      · exact Finset.sum_congr rfl fun x _ ↦ by rw [Polynomial.count_roots, nsmul_eq_mul]
      · intro x hx hnot
        have hx0 : x = 0 := by by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hx⟩)
        subst hx0; simp [zero_pow (by omega : d ≠ 0)]
    rw [h1]
    refine Finset.sum_subset hsub fun x hxS hnot ↦ ?_
    have hne0 : x ≠ 0 := fun h0 ↦ hS0 (h0 ▸ hxS)
    have hnot_root : x ∉ R.roots.toFinset := fun hmem ↦ hnot (Finset.mem_erase.mpr ⟨hne0, hmem⟩)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0] at hnot_root
    rw [Polynomial.rootMultiplicity_eq_zero hnot_root, Nat.cast_zero, zero_mul]
  have hsubP : P.roots.toFinset.erase 0 ⊆ S :=
    Finset.erase_subset_erase 0 Finset.subset_union_left
  have hsubQ : Q.roots.toFinset.erase 0 ⊆ S :=
    Finset.erase_subset_erase 0 Finset.subset_union_right
  have heq_S : ∀ μ ∈ S, (P.rootMultiplicity μ : ℂ) = (Q.rootMultiplicity μ : ℂ) :=
    Finset.eq_of_forall_sum_mul_pow_eq hS0 fun d hd _ ↦ by
      rw [← hS_pow P hP.ne_zero d hd hsubP, ← hS_pow Q hQ.ne_zero d hd hsubQ, hpow d hd]
  have hmult_ne : ∀ μ : ℂ, μ ≠ 0 → P.rootMultiplicity μ = Q.rootMultiplicity μ := fun μ hμ0 ↦ by
    by_cases hmem : μ ∈ S
    · exact Nat.cast_injective (heq_S μ hmem)
    · have hnotP : ¬ P.IsRoot μ := fun hrP ↦ hmem (Finset.mem_erase.mpr ⟨hμ0,
        Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hP.ne_zero).mpr hrP))⟩)
      have hnotQ : ¬ Q.IsRoot μ := fun hrQ ↦ hmem (Finset.mem_erase.mpr ⟨hμ0,
        Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hQ.ne_zero).mpr hrQ))⟩)
      rw [Polynomial.rootMultiplicity_eq_zero hnotP, Polynomial.rootMultiplicity_eq_zero hnotQ]
  have hcard_split : ∀ R : ℂ[X], R ≠ 0 → R.roots.toFinset.erase 0 ⊆ S →
      Multiset.card R.roots = R.rootMultiplicity 0 + ∑ μ ∈ S, R.rootMultiplicity μ := by
    intro R hR0 hsub
    have htot : Multiset.card R.roots = ∑ μ ∈ insert (0 : ℂ) S, Multiset.count μ R.roots := by
      rw [← Multiset.toFinset_sum_count_eq R.roots]
      refine Finset.sum_subset (fun μ hμ ↦ ?_)
        (fun μ _ hnot ↦ Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hnot))
      by_cases h0 : μ = 0
      · subst h0; exact Finset.mem_insert_self 0 S
      · exact Finset.mem_insert_of_mem (hsub (Finset.mem_erase.mpr ⟨h0, hμ⟩))
    rw [htot, Finset.sum_insert hS0, Polynomial.count_roots]
    exact congrArg (R.rootMultiplicity 0 + ·)
      (Finset.sum_congr rfl fun μ _ ↦ Polynomial.count_roots R)
  have hcardP := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hcardQ := (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm
  have hsum_eq : ∑ μ ∈ S, P.rootMultiplicity μ = ∑ μ ∈ S, Q.rootMultiplicity μ :=
    Finset.sum_congr rfl fun μ hμ ↦ hmult_ne μ (Finset.ne_of_mem_erase hμ)
  have hmult_zero : P.rootMultiplicity 0 = Q.rootMultiplicity 0 := by
    have := hcard_split P hP.ne_zero hsubP
    have := hcard_split Q hQ.ne_zero hsubQ
    omega
  have hroots : P.roots = Q.roots := Multiset.ext.mpr fun μ ↦ by
    rw [Polynomial.count_roots, Polynomial.count_roots]
    rcases eq_or_ne μ 0 with rfl | h0
    · exact hmult_zero
    · exact hmult_ne μ h0
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP,
    (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ, hroots]

end Polynomial

namespace Hypermatrix

private lemma getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

/-! ### Section 2: Rooted multi-indices, `ofMatrix` compatibility, and spectral moments -/

section RootedIdxAndMoments
variable {r : ℕ} {V W : Type*}

/-- Form an order-`r` multi-index `Fin r → V` from a root coordinate `i : V` and tail
`tail : Fin (r - 1) → V` (vacuous when `r = 0`). -/
def rootedIdx (i : V) (tail : Fin (r - 1) → V) : Fin r → V :=
  fun k ↦ if hk : k.val = 0 then i else tail ⟨k.val - 1, by omega⟩

theorem rootedIdx_def (i : V) (tail : Fin (r - 1) → V) :
    rootedIdx i tail = fun k ↦ if hk : k.val = 0 then i else tail ⟨k.val - 1, by omega⟩ := rfl

@[simp, grind =] theorem rootedIdx_apply (i : V) (tail : Fin (r - 1) → V) (k : Fin r) :
    rootedIdx i tail k = if hk : k.val = 0 then i else tail ⟨k.val - 1, by omega⟩ := rfl

@[simp, grind =] theorem rootedIdx_succ {s : ℕ} (i : V) (tail : Fin s → V) :
    rootedIdx (r := s + 1) i tail = Fin.cons i tail :=
  funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k

@[simp] theorem comp_rootedIdx (f : W → V) (i : W) (tail : Fin (r - 1) → W) :
    f ∘ rootedIdx i tail = rootedIdx (f i) (f ∘ tail) := by
  funext k; simp only [Function.comp_apply, rootedIdx_apply]; split_ifs <;> rfl

/-- For `1 ≤ r`, `rootedIdx i tail` agrees with `Fin.cons i tail` composed with `finCongr`. -/
theorem rootedIdx_eq_cons_comp (hr : 1 ≤ r) (i : V) (tail : Fin (r - 1) → V) :
    rootedIdx i tail = Fin.cons i tail ∘ finCongr (Nat.sub_add_cancel hr).symm := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k

/-- Reindexing `ofMatrix M` along `e : W ≃ V` coincides with `ofMatrix (M.submatrix e e)`. -/
@[simp] theorem reindex_ofMatrix {R : Type*} (e : W ≃ V) (M : Matrix V V R) :
    reindex e (ofMatrix M) = ofMatrix (M.submatrix e e) := rfl

/-- `x` is a hypermatrix eigenvector of `ofMatrix M` iff `x ≠ 0` and `M *ᵥ x = μ • x`. -/
theorem isEigenvector_ofMatrix_iff {R : Type*} [Fintype V] [CommSemiring R]
    (M : Matrix V V R) (μ : R) (x : V → R) :
    (ofMatrix M).IsEigenvector μ x ↔ x ≠ 0 ∧ M *ᵥ x = μ • x := by
  have hp : powVec (2 - 1) x = x := funext fun i ↦ pow_one (x i)
  rw [isEigenvector_iff, contract_ofMatrix, hp]

/-- Over a field `K`, `μ` is an eigenvalue of `ofMatrix M` iff `μ` is a root of `M.charpoly`. -/
theorem isEigenvalue_ofMatrix_iff {K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (M : Matrix V V K) (μ : K) :
    (ofMatrix M).IsEigenvalue μ ↔ M.charpoly.IsRoot μ := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def,
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [isEigenvalue_iff, isEigenvector_ofMatrix_iff, Matrix.sub_mulVec, sub_eq_zero]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hdiag : (Matrix.diagonal fun _ : V ↦ (algebraMap K K) μ) *ᵥ x = μ • x :=
    funext fun i ↦ by simp [Matrix.mulVec_diagonal]
  rw [hdiag, eq_comm]

/-- Algebraic multiplicity of `μ : ℂ` as a root of `A.charpoly`. -/
noncomputable def algMultiplicity [Fintype V] [DecidableEq V]
    (A : Hypermatrix r V ℂ) (μ : ℂ) : ℕ :=
  A.charpoly.rootMultiplicity μ

theorem algMultiplicity_def [Fintype V] [DecidableEq V]
    (A : Hypermatrix r V ℂ) (μ : ℂ) :
    A.algMultiplicity μ = A.charpoly.rootMultiplicity μ := rfl

/-- Common algebraic multiplicity of the `r`-th roots of `s : ℂ` in `A.charpoly`, evaluated at the
principal complex `r`-th root `s ^ ((r : ℂ)⁻¹)`. -/
noncomputable def orbitMultiplicity [Fintype V] [DecidableEq V]
    (A : Hypermatrix r V ℂ) (s : ℂ) : ℕ :=
  A.algMultiplicity (s ^ ((r : ℂ)⁻¹))

theorem orbitMultiplicity_def [Fintype V] [DecidableEq V]
    (A : Hypermatrix r V ℂ) (s : ℂ) :
    A.orbitMultiplicity s = A.algMultiplicity (s ^ ((r : ℂ)⁻¹)) := rfl

/-- Order-`d` spectral moment `S_d(A) = ∑_{λ ∈ roots(φ_A)} λ^d` of `A : Hypermatrix r V ℂ`. -/
noncomputable def spectralMoment [Fintype V] [DecidableEq V]
    (A : Hypermatrix r V ℂ) (d : ℕ) : ℂ :=
  (A.charpoly.roots.map (· ^ d)).sum

theorem spectralMoment_def [Fintype V] [DecidableEq V]
    (A : Hypermatrix r V ℂ) (d : ℕ) :
    A.spectralMoment d = (A.charpoly.roots.map (· ^ d)).sum := rfl

/-- Over the algebraically closed field `ℂ`, `A.charpoly` splits into linear factors. -/
theorem splits_charpoly [Fintype V] [DecidableEq V] (A : Hypermatrix r V ℂ) :
    A.charpoly.Splits :=
  IsAlgClosed.splits A.charpoly

end RootedIdxAndMoments

/-! ### Section 3: Shao–Qi–Hu multi-digraph closed walk counts and trace sums -/

section ShaoQiHu

/-- Number of vertex-sequence closed walks `w : Fin (L + 1) → V` (`w 0 = w (Fin.last L)`)
traversing every directed pair `(u, v)` with exact multiplicity `m u v` (and `0` when `L = 0`). -/
def multiArcClosedWalkCount {V : Type*} [Fintype V] [DecidableEq V] (m : V → V → ℕ) : ℕ :=
  let L := ∑ u : V, ∑ v : V, m u v
  if L = 0 then 0
  else Fintype.card { w : Fin (L + 1) → V //
    w 0 = w (Fin.last L) ∧ ∀ u v : V, #{t : Fin L | w t.castSucc = u ∧ w t.succ = v} = m u v }

theorem multiArcClosedWalkCount_def {V : Type*} [Fintype V] [DecidableEq V] (m : V → V → ℕ) :
    multiArcClosedWalkCount m =
      let L := ∑ u : V, ∑ v : V, m u v
      if L = 0 then 0
      else Fintype.card { w : Fin (L + 1) → V //
        w 0 = w (Fin.last L) ∧
          ∀ u v : V, #{t : Fin L | w t.castSucc = u ∧ w t.succ = v} = m u v } := rfl

theorem multiArcClosedWalkCount_of_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {m : V → V → ℕ} (h0 : (∑ u : V, ∑ v : V, m u v) = 0) :
    multiArcClosedWalkCount m = 0 := by
  simp [multiArcClosedWalkCount_def, h0]

private lemma walkCountAux_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : W ≃ V) (m : V → V → ℕ) {LV LW : ℕ} (hL : LW = LV) :
    Fintype.card { w : Fin (LW + 1) → W //
      w 0 = w (Fin.last LW) ∧
        ∀ u v : W, #{t : Fin LW | w t.castSucc = u ∧ w t.succ = v} = m (e u) (e v) } =
    Fintype.card { w : Fin (LV + 1) → V //
      w 0 = w (Fin.last LV) ∧
        ∀ u v : V, #{t : Fin LV | w t.castSucc = u ∧ w t.succ = v} = m u v } := by
  subst hL
  refine Fintype.card_congr
    { toFun := fun w ↦ ⟨e ∘ w.val, ?_⟩
      invFun := fun w ↦ ⟨e.symm ∘ w.val, ?_⟩
      left_inv := fun w ↦ Subtype.ext (funext fun i ↦ e.symm_apply_apply (w.val i))
      right_inv := fun w ↦ Subtype.ext (funext fun i ↦ e.apply_symm_apply (w.val i)) }
  · refine ⟨congrArg e w.property.1, fun u v ↦ ?_⟩
    simpa [Function.comp_apply, e.eq_symm_apply] using w.property.2 (e.symm u) (e.symm v)
  · refine ⟨congrArg e.symm w.property.1, fun u v ↦ ?_⟩
    have heq : ∀ t : Fin LW, (e.symm (w.val t.castSucc) = u ∧ e.symm (w.val t.succ) = v) ↔
        (w.val t.castSucc = e u ∧ w.val t.succ = e v) := fun t ↦ by simp [e.symm_apply_eq]
    simpa [heq] using w.property.2 (e u) (e v)

/-- Invariance of `multiArcClosedWalkCount` under vertex reindexing `e : W ≃ V`. -/
theorem multiArcClosedWalkCount_comp {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : W ≃ V) (m : V → V → ℕ) :
    multiArcClosedWalkCount (fun u v ↦ m (e u) (e v)) = multiArcClosedWalkCount m := by
  have hL : (∑ u : W, ∑ v : W, m (e u) (e v)) = ∑ u : V, ∑ v : V, m u v := by
    rw [e.sum_comp (fun u ↦ ∑ v : W, m u (e v))]
    exact Finset.sum_congr rfl fun u _ ↦ e.sum_comp (m u)
  rw [multiArcClosedWalkCount_def, multiArcClosedWalkCount_def]
  dsimp only
  by_cases h0 : (∑ u : V, ∑ v : V, m u v) = 0
  · have h0W : (∑ u : W, ∑ v : W, m (e u) (e v)) = 0 := hL.trans h0
    simp [h0, h0W]
  · have h0W : (∑ u : W, ∑ v : W, m (e u) (e v)) ≠ 0 := fun h ↦ h0 (hL.symm.trans h)
    simp only [h0, h0W, ↓reduceIte]
    exact walkCountAux_congr e m hL

/-- Shao–Qi–Hu ordered `d`-tuple family `ℱ_d` of pairs
`(i_j, α_j) ∈ Fin n × (Fin (r - 1) → Fin n)` with `i_0 ≤ i_1 ≤ ⋯ ≤ i_{d-1}`. -/
abbrev OrderedTupleFamily (n r d : ℕ) : Type :=
  { f : Fin d → Fin n × (Fin (r - 1) → Fin n) // Monotone (fun j ↦ (f j).1) }

/-- Entry product `π_f(A) = ∏_{j=0}^{d-1} A(i_j, α_j)` of `f : OrderedTupleFamily n r d`. -/
def orderedTupleEntryProd {n r d : ℕ} {R : Type*} [CommMonoid R]
    (A : Hypermatrix r (Fin n) R) (f : OrderedTupleFamily n r d) : R :=
  ∏ j : Fin d, A (rootedIdx (f.val j).1 (f.val j).2)

theorem orderedTupleEntryProd_def {n r d : ℕ} {R : Type*} [CommMonoid R]
    (A : Hypermatrix r (Fin n) R) (f : OrderedTupleFamily n r d) :
    orderedTupleEntryProd A f = ∏ j : Fin d, A (rootedIdx (f.val j).1 (f.val j).2) := rfl

/-- Multiplicity of arc `(u, v)` in the arc multiset `Θ(f)` of `f : OrderedTupleFamily n r d`. -/
def orderedTupleArcMult {n r d : ℕ} (f : OrderedTupleFamily n r d) (u v : Fin n) : ℕ :=
  ∑ j : Fin d, if (f.val j).1 = u then #{t : Fin (r - 1) | (f.val j).2 t = v} else 0

theorem orderedTupleArcMult_def {n r d : ℕ} (f : OrderedTupleFamily n r d) (u v : Fin n) :
    orderedTupleArcMult f u v =
      ∑ j : Fin d, if (f.val j).1 = u then #{t : Fin (r - 1) | (f.val j).2 t = v} else 0 := rfl

/-- Arc-multiplicity factorial product `b(f) = ∏_{u, v} m_f(u, v)!`. -/
def orderedTupleArcFactProd {n r d : ℕ} (f : OrderedTupleFamily n r d) : ℕ :=
  ∏ u : Fin n, ∏ v : Fin n, (orderedTupleArcMult f u v).factorial

theorem orderedTupleArcFactProd_def {n r d : ℕ} (f : OrderedTupleFamily n r d) :
    orderedTupleArcFactProd f =
      ∏ u : Fin n, ∏ v : Fin n, (orderedTupleArcMult f u v).factorial := rfl

/-- Outdegree factorial product `c(f) = ∏_u (∑_v m_f(u, v))!`. -/
def orderedTupleOutdegFactProd {n r d : ℕ} (f : OrderedTupleFamily n r d) : ℕ :=
  ∏ u : Fin n, (∑ v : Fin n, orderedTupleArcMult f u v).factorial

theorem orderedTupleOutdegFactProd_def {n r d : ℕ} (f : OrderedTupleFamily n r d) :
    orderedTupleOutdegFactProd f =
      ∏ u : Fin n, (∑ v : Fin n, orderedTupleArcMult f u v).factorial := rfl

/-- Strict positivity of `orderedTupleOutdegFactProd f` (`0 < c(f)`). -/
theorem orderedTupleOutdegFactProd_pos {n r d : ℕ} (f : OrderedTupleFamily n r d) :
    0 < orderedTupleOutdegFactProd f :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Number of Eulerian closed walks `|𝒲(f)|` using all arcs of `Θ(f)`. -/
def orderedTupleWalkCount {n r d : ℕ} (f : OrderedTupleFamily n r d) : ℕ :=
  multiArcClosedWalkCount (orderedTupleArcMult f)

theorem orderedTupleWalkCount_def {n r d : ℕ} (f : OrderedTupleFamily n r d) :
    orderedTupleWalkCount f = multiArcClosedWalkCount (orderedTupleArcMult f) := rfl

/-- Unscaled Shao–Qi–Hu ordered trace sum `∑_{f ∈ ℱ_d} (b(f) / c(f)) * π_f(A) * |𝒲(f)|` on
`Fin n`. -/
def orderedShaoQiHuSum {n r : ℕ} {K : Type*} [Semifield K]
    (A : Hypermatrix r (Fin n) K) (d : ℕ) : K :=
  ∑ f : OrderedTupleFamily n r d,
    ((orderedTupleArcFactProd f : K) / (orderedTupleOutdegFactProd f : K)) *
      orderedTupleEntryProd A f * (orderedTupleWalkCount f : K)

theorem orderedShaoQiHuSum_def {n r : ℕ} {K : Type*} [Semifield K]
    (A : Hypermatrix r (Fin n) K) (d : ℕ) :
    orderedShaoQiHuSum A d = ∑ f : OrderedTupleFamily n r d,
      ((orderedTupleArcFactProd f : K) / (orderedTupleOutdegFactProd f : K)) *
        orderedTupleEntryProd A f * (orderedTupleWalkCount f : K) := rfl

/-- Basis-free root-grouped tuple family
`{ L : V → List (Fin (r - 1) → V) // ∑ v, (L v).length = d }` grouping the ordered tails rooted at
each vertex `v : V`. -/
abbrev RootedTupleFamily (V : Type*) [Fintype V] (r d : ℕ) : Type _ :=
  { L : V → List (Fin (r - 1) → V) // ∑ v : V, (L v).length = d }

/-- Equivalence between `RootedTupleFamily V r d` and length-bounded dependent functions. -/
def rootedTupleBoundEquiv (V : Type*) [Fintype V] (r d : ℕ) :
    RootedTupleFamily V r d ≃
      { g : V → Σ k : Fin (d + 1), (Fin k.val → Fin (r - 1) → V) // ∑ v : V, (g v).1.val = d } where
  toFun L :=
    ⟨fun v ↦
      ⟨⟨(L.val v).length, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans_eq L.property)⟩,
       fun i ↦ (L.val v)[i.val]'i.isLt⟩,
     L.property⟩
  invFun g := ⟨fun v ↦ List.ofFn (g.val v).2, by simpa [List.length_ofFn] using g.property⟩
  left_inv L := Subtype.ext (funext fun v ↦ by simp)
  right_inv g := Subtype.ext (funext fun v ↦ by
    have H : ∀ {k₁ k₂ : Fin (d + 1)} {f₁ : Fin k₁.val → Fin (r - 1) → V}
        {f₂ : Fin k₂.val → Fin (r - 1) → V} (hk : k₁.val = k₂.val),
        (∀ i h₁ h₂, f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩) →
        (⟨k₁, f₁⟩ : Σ k : Fin (d + 1), (Fin k.val → Fin (r - 1) → V)) = ⟨k₂, f₂⟩ := by
      intro k₁ k₂ f₁ f₂ hk hf
      have hk' : k₁ = k₂ := Fin.ext hk
      subst hk'; congr; funext i; exact hf i.val i.isLt i.isLt
    exact H List.length_ofFn fun i _ _ ↦ by simp)

/-- Finite enumeration of `RootedTupleFamily V r d`. -/
noncomputable instance instFintypeRootedTupleFamily (V : Type*) [Fintype V] (r d : ℕ) :
    Fintype (RootedTupleFamily V r d) := by
  classical
  exact Fintype.ofEquiv _ (rootedTupleBoundEquiv V r d).symm

/-- Entry product `∏_{v : V} ∏_{α ∈ L v} A(v, α)` of `L : RootedTupleFamily V r d`. -/
def rootedTupleEntryProd {V : Type*} [Fintype V] {r d : ℕ} {R : Type*} [CommMonoid R]
    (A : Hypermatrix r V R) (L : RootedTupleFamily V r d) : R :=
  ∏ v : V, ((L.val v).map fun α ↦ A (rootedIdx v α)).prod

theorem rootedTupleEntryProd_def {V : Type*} [Fintype V] {r d : ℕ} {R : Type*} [CommMonoid R]
    (A : Hypermatrix r V R) (L : RootedTupleFamily V r d) :
    rootedTupleEntryProd A L = ∏ v : V, ((L.val v).map fun α ↦ A (rootedIdx v α)).prod := rfl

/-- Multiplicity of arc `(u, v)` in `L : RootedTupleFamily V r d`. -/
noncomputable def rootedTupleArcMult {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) (u v : V) : ℕ := by
  classical
  exact ((L.val u).map fun α ↦ #{t : Fin (r - 1) | α t = v}).sum

theorem rootedTupleArcMult_def {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) (u v : V) :
    rootedTupleArcMult L u v =
      by classical exact ((L.val u).map fun α ↦ #{t : Fin (r - 1) | α t = v}).sum := rfl

/-- Arc-multiplicity factorial product `b(L) = ∏_{u, v} m_L(u, v)!`. -/
noncomputable def rootedTupleArcFactProd {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) : ℕ :=
  ∏ u : V, ∏ v : V, (rootedTupleArcMult L u v).factorial

theorem rootedTupleArcFactProd_def {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) :
    rootedTupleArcFactProd L = ∏ u : V, ∏ v : V, (rootedTupleArcMult L u v).factorial := rfl

/-- Outdegree factorial product `c(L) = ∏_u (∑_v m_L(u, v))!`. -/
noncomputable def rootedTupleOutdegFactProd {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) : ℕ :=
  ∏ u : V, (∑ v : V, rootedTupleArcMult L u v).factorial

theorem rootedTupleOutdegFactProd_def {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) :
    rootedTupleOutdegFactProd L = ∏ u : V, (∑ v : V, rootedTupleArcMult L u v).factorial := rfl

/-- Strict positivity of `rootedTupleOutdegFactProd L`. -/
theorem rootedTupleOutdegFactProd_pos {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) :
    0 < rootedTupleOutdegFactProd L :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Number of Eulerian closed walks using all arcs of `L : RootedTupleFamily V r d`. -/
noncomputable def rootedTupleWalkCount {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) : ℕ := by
  classical
  exact multiArcClosedWalkCount (rootedTupleArcMult L)

theorem rootedTupleWalkCount_def {V : Type*} [Fintype V] {r d : ℕ}
    (L : RootedTupleFamily V r d) :
    rootedTupleWalkCount L =
      by classical exact multiArcClosedWalkCount (rootedTupleArcMult L) := rfl

/-- Basis-free Shao–Qi–Hu combinatorial trace sum
`∑_{L : RootedTupleFamily V r d} (b(L) / c(L)) * π_L(A) * |𝒲(L)|`. -/
noncomputable def shaoQiHuTraceSum {r : ℕ} {V : Type*} [Fintype V] {K : Type*} [Semifield K]
    (A : Hypermatrix r V K) (d : ℕ) : K :=
  ∑ L : RootedTupleFamily V r d,
    ((rootedTupleArcFactProd L : K) / (rootedTupleOutdegFactProd L : K)) *
      rootedTupleEntryProd A L * (rootedTupleWalkCount L : K)

theorem shaoQiHuTraceSum_def {r : ℕ} {V : Type*} [Fintype V] {K : Type*} [Semifield K]
    (A : Hypermatrix r V K) (d : ℕ) :
    A.shaoQiHuTraceSum d = ∑ L : RootedTupleFamily V r d,
      ((rootedTupleArcFactProd L : K) / (rootedTupleOutdegFactProd L : K)) *
        rootedTupleEntryProd A L * (rootedTupleWalkCount L : K) := rfl

private def reindexRootedTupleFamily {V W : Type*} [Fintype V] [Fintype W] {r d : ℕ}
    (e : W ≃ V) : RootedTupleFamily V r d ≃ RootedTupleFamily W r d where
  toFun L := ⟨fun w ↦ (L.val (e w)).map (e.symm ∘ ·), by
    simpa [List.length_map] using (e.sum_comp (fun v ↦ (L.val v).length)).trans L.property⟩
  invFun L := ⟨fun v ↦ (L.val (e.symm v)).map (e ∘ ·), by
    simpa [List.length_map] using (e.symm.sum_comp (fun w ↦ (L.val w).length)).trans L.property⟩
  left_inv L := Subtype.ext (funext fun v ↦ by simp [List.map_map, Function.comp_def])
  right_inv L := Subtype.ext (funext fun w ↦ by simp [List.map_map, Function.comp_def])

/-- Reindexing invariance of `shaoQiHuTraceSum` along any equivalence `e : W ≃ V`. -/
theorem shaoQiHuTraceSum_reindex {r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {K : Type*} [Semifield K] (e : W ≃ V) (A : Hypermatrix r V K) (d : ℕ) :
    (A.reindex e).shaoQiHuTraceSum d = A.shaoQiHuTraceSum d := by
  classical
  rw [shaoQiHuTraceSum_def, shaoQiHuTraceSum_def]
  let φ := reindexRootedTupleFamily (r := r) (d := d) e
  rw [← φ.sum_comp]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  set L' := φ L
  have hentry : rootedTupleEntryProd (A.reindex e) L' = rootedTupleEntryProd A L := by
    rw [rootedTupleEntryProd_def, rootedTupleEntryProd_def,
      ← e.prod_comp (fun v ↦ ((L.val v).map fun α ↦ A (rootedIdx v α)).prod)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [L', φ, reindexRootedTupleFamily, Equiv.coe_fn_mk, List.map_map]
    congr 1; refine List.map_congr_left fun α _ ↦ ?_
    have he : (e ∘ e.symm ∘ α) = α := funext fun t ↦ e.apply_symm_apply (α t)
    simp [he]
  have hmult : ∀ u v : W, rootedTupleArcMult L' u v = rootedTupleArcMult L (e u) (e v) := by
    intro u v
    rw [rootedTupleArcMult_def, rootedTupleArcMult_def]
    dsimp only [L', φ, reindexRootedTupleFamily, Equiv.coe_fn_mk]
    rw [List.map_map]
    congr 1; refine List.map_congr_left fun α _ ↦ ?_
    simp only [Function.comp_apply]
    exact congrArg Finset.card (Finset.ext fun t ↦ by simp [e.symm_apply_eq])
  have hfact : rootedTupleArcFactProd L' = rootedTupleArcFactProd L := by
    rw [rootedTupleArcFactProd_def, rootedTupleArcFactProd_def,
      ← e.prod_comp (fun u ↦ ∏ v : V, (rootedTupleArcMult L u v).factorial)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [← e.prod_comp (fun v ↦ (rootedTupleArcMult L (e u) v).factorial)]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [hmult]
  have houtdeg : rootedTupleOutdegFactProd L' = rootedTupleOutdegFactProd L := by
    rw [rootedTupleOutdegFactProd_def, rootedTupleOutdegFactProd_def,
      ← e.prod_comp (fun u ↦ (∑ v : V, rootedTupleArcMult L u v).factorial)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    congr 1
    rw [← e.sum_comp (fun v ↦ rootedTupleArcMult L (e u) v)]
    exact Finset.sum_congr rfl fun v _ ↦ hmult u v
  have hwalk : rootedTupleWalkCount L' = rootedTupleWalkCount L := by
    rw [rootedTupleWalkCount_def, rootedTupleWalkCount_def]
    have hfn : rootedTupleArcMult L' = fun u v ↦ rootedTupleArcMult L (e u) (e v) :=
      funext fun u ↦ funext fun v ↦ hmult u v
    rw [hfn, multiArcClosedWalkCount_comp]
  rw [hentry, hfact, houtdeg, hwalk]

private def toSortedList {Y : Type*} : {k : ℕ} → (Fin k → List Y) → List (Fin k × Y)
  | 0, _ => []
  | _ + 1, L => (L 0).map (0, ·) ++ (toSortedList (L ∘ Fin.succ)).map (Prod.map Fin.succ id)

private def ofSortedList {Y : Type*} {k : ℕ} (l : List (Fin k × Y)) (v : Fin k) : List Y :=
  (l.filter fun p ↦ decide (p.1 = v)).map Prod.snd

private lemma toSortedList_nil {Y : Type*} :
    ∀ {k : ℕ}, toSortedList (fun _ : Fin k ↦ ([] : List Y)) = []
  | 0 => rfl
  | _ + 1 => by simp [toSortedList, Function.comp_def, toSortedList_nil]

private lemma length_toSortedList {Y : Type*} :
    ∀ {k : ℕ} (L : Fin k → List Y), (toSortedList L).length = ∑ v : Fin k, (L v).length
  | 0, _ => by simp [toSortedList]
  | _ + 1, L => by
    rw [toSortedList, List.length_append, List.length_map, List.length_map,
      length_toSortedList, Fin.sum_univ_succ]
    rfl

private lemma pairwise_toSortedList {Y : Type*} :
    ∀ {k : ℕ} (L : Fin k → List Y), (toSortedList L).Pairwise (fun a b ↦ a.1 ≤ b.1)
  | 0, _ => by simp [toSortedList]
  | _ + 1, L => by
    rw [toSortedList, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]; intro i j hi hj _; simp
    · rw [List.pairwise_map]
      exact (pairwise_toSortedList (L ∘ Fin.succ)).imp fun hab ↦ Fin.succ_le_succ_iff.mpr hab
    · intro a ha _ _
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact Fin.zero_le _

private lemma ofSortedList_toSortedList {Y : Type*} :
    ∀ {k : ℕ} (L : Fin k → List Y), ofSortedList (toSortedList L) = L
  | 0, _ => funext fun v ↦ Fin.elim0 v
  | _ + 1, L => funext fun v ↦ by
    refine Fin.cases ?_ (fun u ↦ ?_) v
    · simp [toSortedList, ofSortedList, List.filter_append, List.filter_map,
        Function.comp_def, Fin.succ_ne_zero]
    · have ih := congrFun (ofSortedList_toSortedList (L ∘ Fin.succ)) u
      rw [ofSortedList, toSortedList, List.filter_append, List.map_append]
      have hleft : (List.filter (fun p : Fin (_ + 1) × Y ↦ decide (p.1 = u.succ))
          (List.map (0, ·) (L 0))).map Prod.snd = [] := by
        simp [List.filter_map, Function.comp_def, (Fin.succ_ne_zero u).symm]
      have hright : (List.filter (fun p : Fin (_ + 1) × Y ↦ decide (p.1 = u.succ))
          (List.map (Prod.map Fin.succ id) (toSortedList (L ∘ Fin.succ)))).map Prod.snd =
          ofSortedList (toSortedList (L ∘ Fin.succ)) u := by
        simp [ofSortedList, List.filter_map, Function.comp_def, Fin.succ_inj]
      rw [hleft, List.nil_append, hright, ih]
      rfl

private lemma ofSortedList_map_succ_zero {Y : Type*} {k : ℕ} (l' : List (Fin k × Y)) :
    ofSortedList (l'.map (Prod.map Fin.succ id)) 0 = [] := by
  simp [ofSortedList, List.filter_map, Function.comp_def, Fin.succ_ne_zero]

private lemma ofSortedList_map_succ_succ {Y : Type*} {k : ℕ} (l' : List (Fin k × Y)) (u : Fin k) :
    ofSortedList (l'.map (Prod.map Fin.succ id)) u.succ = ofSortedList l' u := by
  simp [ofSortedList, List.filter_map, Function.comp_def, Fin.succ_inj]

private lemma exists_map_succ_of_forall_ne_zero {Y : Type*} {k : ℕ} :
    ∀ {l : List (Fin (k + 1) × Y)}, (∀ p ∈ l, p.1 ≠ 0) →
      ∃ l' : List (Fin k × Y), l = l'.map (Prod.map Fin.succ id)
  | [], _ => ⟨[], rfl⟩
  | (v, y) :: rest, h => by
    obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero (h (v, y) List.mem_cons_self)
    obtain ⟨l', rfl⟩ := exists_map_succ_of_forall_ne_zero
      (fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
    exact ⟨(u, y) :: l', rfl⟩

private lemma toSortedList_ofSortedList {Y : Type*} :
    ∀ {k : ℕ} {l : List (Fin k × Y)},
      l.Pairwise (fun a b ↦ a.1 ≤ b.1) → toSortedList (ofSortedList l) = l
  | 0, [], _ => rfl
  | 0, (v, _) :: _, _ => Fin.elim0 v
  | _ + 1, [], _ => toSortedList_nil
  | k + 1, (v, y) :: rest, hl => by
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨u, rfl⟩
    · have h0 : ofSortedList ((0, y) :: rest) 0 = y :: ofSortedList rest 0 := by
        simp [ofSortedList]
      have hsucc : ofSortedList ((0, y) :: rest) ∘ Fin.succ = ofSortedList rest ∘ Fin.succ := by
        funext w; simp [ofSortedList, (Fin.succ_ne_zero w).symm]
      rw [toSortedList, h0, hsucc, List.map_cons, List.cons_append]
      change (0, y) :: toSortedList (ofSortedList rest) = (0, y) :: rest
      rw [toSortedList_ofSortedList (List.pairwise_cons.mp hl).2]
    · have hall : ∀ p ∈ ((u.succ, y) :: rest), p.1 ≠ 0 := fun p hp ↦ by
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact Fin.succ_ne_zero u
        · have hle : u.succ ≤ p.1 := (List.pairwise_cons.mp hl).1 p hrest
          exact fun h0 ↦ absurd (h0 ▸ hle) (not_le_of_gt (Fin.succ_pos u))
      obtain ⟨l', hl'⟩ := exists_map_succ_of_forall_ne_zero hall
      rw [hl'] at hl ⊢
      have hl'_pw : l'.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
        rw [List.pairwise_map] at hl
        exact hl.imp fun hab ↦ Fin.succ_le_succ_iff.mp hab
      have hsucc : ofSortedList (l'.map (Prod.map Fin.succ id)) ∘ Fin.succ = ofSortedList l' :=
        funext (ofSortedList_map_succ_succ l')
      rw [toSortedList, ofSortedList_map_succ_zero, hsucc,
        List.map_nil, List.nil_append, toSortedList_ofSortedList hl'_pw]

private lemma prod_toSortedList {Y R : Type*} [CommMonoid R] :
    ∀ {k : ℕ} (L : Fin k → List Y) (g : Fin k → Y → R),
      ((toSortedList L).map fun p ↦ g p.1 p.2).prod = ∏ v : Fin k, ((L v).map (g v)).prod
  | 0, _, _ => by simp [toSortedList]
  | _ + 1, L, g => by
    rw [toSortedList, List.map_append, List.prod_append, List.map_map, List.map_map,
      Fin.prod_univ_succ]
    congr 1
    exact prod_toSortedList (L ∘ Fin.succ) (fun v y ↦ g v.succ y)

private lemma sum_toSortedList {Y : Type*} :
    ∀ {k : ℕ} (L : Fin k → List Y) (h : Fin k → Y → ℕ),
      ((toSortedList L).map fun p ↦ h p.1 p.2).sum = ∑ v : Fin k, ((L v).map (h v)).sum
  | 0, _, _ => by simp [toSortedList]
  | _ + 1, L, h => by
    rw [toSortedList, List.map_append, List.sum_append, List.map_map, List.map_map,
      Fin.sum_univ_succ]
    congr 1
    exact sum_toSortedList (L ∘ Fin.succ) (fun v y ↦ h v.succ y)

private def orderedTupleEquivRooted (n r d : ℕ) :
    OrderedTupleFamily n r d ≃ RootedTupleFamily (Fin n) r d where
  toFun f := ⟨ofSortedList (List.ofFn f.val), by
    have hpw : (List.ofFn f.val).Pairwise (fun a b ↦ a.1 ≤ b.1) :=
      List.pairwise_ofFn.mpr fun i j hij ↦ f.property hij.le
    rw [← length_toSortedList, toSortedList_ofSortedList hpw, List.length_ofFn]⟩
  invFun L := ⟨fun j ↦
      (toSortedList L.val)[j.val]'(by rw [length_toSortedList, L.property]; exact j.isLt), by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (pairwise_toSortedList L.val) i.val j.val _ _ hlt⟩
  left_inv f := Subtype.ext (funext fun j ↦ by
    have hpw : (List.ofFn f.val).Pairwise (fun a b ↦ a.1 ≤ b.1) :=
      List.pairwise_ofFn.mpr fun i k hik ↦ f.property hik.le
    have heq : toSortedList (ofSortedList (List.ofFn f.val)) = List.ofFn f.val :=
      toSortedList_ofSortedList hpw
    exact (getElem_eq_of_eq heq j.val _ (by simp)).trans (List.getElem_ofFn _))
  right_inv L := Subtype.ext (by
    dsimp only
    have hfn : (List.ofFn fun j : Fin d ↦
        (toSortedList L.val)[j.val]'(by rw [length_toSortedList, L.property]; exact j.isLt)) =
        toSortedList L.val :=
      List.ext_getElem (by rw [List.length_ofFn, length_toSortedList, L.property]) fun i _ _ ↦ by
          simp
    rw [hfn, ofSortedList_toSortedList])

/-- On `Fin n`, `shaoQiHuTraceSum` coincides identically with `orderedShaoQiHuSum`. -/
theorem shaoQiHuTraceSum_fin_eq_orderedShaoQiHuSum {n r : ℕ} {K : Type*} [Semifield K]
    (A : Hypermatrix r (Fin n) K) (d : ℕ) :
    A.shaoQiHuTraceSum d = orderedShaoQiHuSum A d := by
  rw [shaoQiHuTraceSum_def, orderedShaoQiHuSum_def, ← (orderedTupleEquivRooted n r d).sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  set L := orderedTupleEquivRooted n r d f
  have hpw : (List.ofFn f.val).Pairwise (fun a b ↦ a.1 ≤ b.1) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ f.property hij.le
  have htoL : toSortedList L.val = List.ofFn f.val := toSortedList_ofSortedList hpw
  have hentry : rootedTupleEntryProd A L = orderedTupleEntryProd A f := by
    rw [rootedTupleEntryProd_def, ← prod_toSortedList L.val (fun v α ↦ A (rootedIdx v α)), htoL,
      List.map_ofFn, List.prod_ofFn]
    rfl
  have hmult : rootedTupleArcMult L = orderedTupleArcMult f := by
    funext u v
    have hdec : rootedTupleArcMult L u v =
        ((L.val u).map fun α ↦ #{t : Fin (r - 1) | α t = v}).sum := by
      rw [rootedTupleArcMult_def]
      congr 1; refine List.map_congr_left fun α _ ↦ ?_
      exact congrArg Finset.card (Finset.ext fun t ↦ by simp)
    rw [hdec, orderedTupleArcMult_def]
    have hsum := sum_toSortedList L.val
      (fun u' α ↦ if u' = u then #{t : Fin (r - 1) | α t = v} else 0)
    rw [htoL, List.map_ofFn, List.sum_ofFn] at hsum
    symm
    refine hsum.trans ?_
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'; simp [hu']
    · exact fun hu ↦ absurd (Finset.mem_univ u) hu
  have hfact : rootedTupleArcFactProd L = orderedTupleArcFactProd f := by
    simp [rootedTupleArcFactProd_def, orderedTupleArcFactProd_def, hmult]
  have houtdeg : rootedTupleOutdegFactProd L = orderedTupleOutdegFactProd f := by
    simp [rootedTupleOutdegFactProd_def, orderedTupleOutdegFactProd_def, hmult]
  have hwalk : rootedTupleWalkCount L = orderedTupleWalkCount f := by
    rw [rootedTupleWalkCount_def, orderedTupleWalkCount_def, hmult]
    exact congrFun (by congr; exact Subsingleton.elim _ _) (orderedTupleArcMult f)
  rw [hentry, hfact, houtdeg, hwalk]

/-- **Basis-independence of the Shao–Qi–Hu trace sum**: for every equivalence `e : Fin n ≃ V`,
`A.shaoQiHuTraceSum d = orderedShaoQiHuSum (A.reindex e) d`. -/
theorem shaoQiHuTraceSum_eq_orderedShaoQiHuSum {n r : ℕ} {V : Type*} [Fintype V]
    {K : Type*} [Semifield K] (e : Fin n ≃ V) (A : Hypermatrix r V K) (d : ℕ) :
    A.shaoQiHuTraceSum d = orderedShaoQiHuSum (A.reindex e) d := by
  rw [← shaoQiHuTraceSum_reindex e A d, shaoQiHuTraceSum_fin_eq_orderedShaoQiHuSum]

/-- At `d = 0`, `orderedShaoQiHuSum A 0 = 0` since every empty tuple family has `0` arcs. -/
@[simp] theorem orderedShaoQiHuSum_zero {n r : ℕ} {K : Type*} [Semifield K]
    (A : Hypermatrix r (Fin n) K) :
    orderedShaoQiHuSum A 0 = 0 := by
  rw [orderedShaoQiHuSum_def]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have h0 : orderedTupleWalkCount f = 0 := by
    rw [orderedTupleWalkCount_def]
    exact multiArcClosedWalkCount_of_sum_eq_zero (by simp [orderedTupleArcMult_def])
  simp [h0]

/-- At `d = 0`, `A.shaoQiHuTraceSum 0 = 0`. -/
@[simp] theorem shaoQiHuTraceSum_zero {r : ℕ} {V : Type*} [Fintype V]
    {K : Type*} [Semifield K] (A : Hypermatrix r V K) :
    A.shaoQiHuTraceSum 0 = 0 := by
  rw [shaoQiHuTraceSum_eq_orderedShaoQiHuSum (Fintype.equivFin V).symm, orderedShaoQiHuSum_zero]

end ShaoQiHu

/-! ### Section 4: Standard-axiom base cases (`r = 2`, `[Unique V]`) and `d = 0` sharpness -/

section BaseCasesAndSharpness

/-- **Order-`2` characteristic polynomial identity** (under standard Lean axioms): for any finite
index type `V` and complex matrix `M : Matrix V V ℂ`, `(ofMatrix M).charpoly = M.charpoly`. -/
theorem charpoly_ofMatrix {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℂ) :
    (ofMatrix M).charpoly = M.charpoly := by
  refine Polynomial.funext fun μ ↦ ?_
  rw [charpoly_eval, det_eq_matrix_det_two, Matrix.eval_charpoly]
  congr 1; ext i j
  simp only [majorizationMatrix_succ_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ofMatrix_apply, Fin.cons_zero, Fin.cons_one, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  have hu : (unitTensor 2 V : Hypermatrix 2 V ℂ) (Fin.cons i fun _ : Fin 1 ↦ j) =
      if i = j then 1 else 0 := by
    rw [unitTensor_apply_of_pos (by decide)]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ((h₁ 1).symm) h₂
    · refine absurd (fun k ↦ ?_) h₁
      cases k using Fin.cases with
      | zero => rfl
      | succ l => simp [h₂]
    · rfl
  rw [hu]; split_ifs <;> ring

/-- **Order-`2` algebraic multiplicity identity** (under standard Lean axioms): for any finite `V`
and `M : Matrix V V ℂ`, `(ofMatrix M).algMultiplicity μ = M.charpoly.rootMultiplicity μ`. -/
theorem algMultiplicity_ofMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (μ : ℂ) :
    (ofMatrix M).algMultiplicity μ = M.charpoly.rootMultiplicity μ := by
  rw [algMultiplicity_def, charpoly_ofMatrix]

/-- **Order-`2` spectral moment identity** (under standard Lean axioms): for any finite `V` and
`M : Matrix V V ℂ`, `(ofMatrix M).spectralMoment d = (M ^ d).trace`. -/
theorem spectralMoment_ofMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (d : ℕ) :
    (ofMatrix M).spectralMoment d = (M ^ d).trace := by
  rw [spectralMoment_def, charpoly_ofMatrix]
  simpa using (Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits M.charpoly) (Polynomial.X ^ d)).symm

/-- **Dimension-`1` characteristic polynomial** (under standard Lean axioms): when `[Unique V]` and
`2 ≤ r`, `A.charpoly = X - C (A default)`. -/
theorem charpoly_of_unique {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Unique V]
    (hr : 2 ≤ r) (A : Hypermatrix r V ℂ) :
    A.charpoly = Polynomial.X - Polynomial.C (A default) := by
  refine Polynomial.funext fun μ ↦ ?_
  rw [charpoly_eval, det_unique_index hr, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hu : (unitTensor r V : Hypermatrix r V ℂ) (fun _ ↦ default) = 1 := by
    rw [unitTensor_apply_of_pos (by omega)]; simp
  have hdef : (fun _ : Fin r ↦ (default : V)) = default := Subsingleton.elim _ _
  rw [hu, mul_one, hdef]

/-- **Dimension-`1` eigenvalue equivalence** (under standard Lean axioms): when `[Unique V]` and
`2 ≤ r`, `μ` is a root of `A.charpoly` if and only if `μ` is an eigenvalue of `A`. -/
theorem isRoot_charpoly_iff_isEigenvalue_of_unique {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] [Unique V] (hr : 2 ≤ r) (A : Hypermatrix r V ℂ) (μ : ℂ) :
    A.charpoly.IsRoot μ ↔ A.IsEigenvalue μ := by
  rw [charpoly_of_unique hr A, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  constructor
  · rintro rfl
    refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 default), funext fun v ↦ ?_⟩
    rw [Subsingleton.elim v default, contract_apply_succ,
      Finset.sum_eq_single (fun _ : Fin (k + 1) ↦ default)]
    · have hcons : consIdx (default : V) (fun _ : Fin (k + 1) ↦ default) = default :=
        Subsingleton.elim _ _
      rw [← consIdx_def, hcons]; simp
    · intro m _ hne; exact absurd (Subsingleton.elim m _) hne
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rintro ⟨x, hx0, hxeq⟩
    have hxd : x default ≠ 0 := fun hd ↦ hx0 (funext fun v ↦ Subsingleton.elim v default ▸ hd)
    have hcon := congrFun hxeq default
    rw [contract_apply_succ, Finset.sum_eq_single (fun _ : Fin (k + 1) ↦ default)] at hcon
    · have hcons : consIdx (default : V) (fun _ : Fin (k + 1) ↦ default) = default :=
        Subsingleton.elim _ _
      rw [← consIdx_def, hcons] at hcon
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Pi.smul_apply, smul_eq_mul, powVec_apply] at hcon
      exact mul_right_cancel₀ (pow_ne_zero (k + 1) hxd) hcon.symm
    · intro m _ hne; exact absurd (Subsingleton.elim m _) hne
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Dimension-`1` spectral moment** (under standard Lean axioms): when `[Unique V]` and `2 ≤ r`,
`A.spectralMoment d = (A default) ^ d`. -/
theorem spectralMoment_of_unique {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Unique V]
    (hr : 2 ≤ r) (A : Hypermatrix r V ℂ) (d : ℕ) :
    A.spectralMoment d = (A default) ^ d := by
  rw [spectralMoment_def, charpoly_of_unique hr A, Polynomial.roots_X_sub_C]; simp

private lemma multiArcClosedWalkCount_of_unique {V : Type*} [Fintype V] [DecidableEq V] [Unique V]
    {m : V → V → ℕ} (hm : 0 < m default default) :
    multiArcClosedWalkCount m = 1 := by
  rw [multiArcClosedWalkCount_def]
  have hsum : (∑ u : V, ∑ v : V, m u v) = m default default := by simp
  dsimp only
  have hne : (∑ u : V, ∑ v : V, m u v) ≠ 0 := by rw [hsum]; omega
  simp only [hne, ↓reduceIte]
  set L := ∑ u : V, ∑ v : V, m u v
  refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ default, rfl, fun u v ↦ ?_⟩, ?_⟩
  · rw [Subsingleton.elim u default, Subsingleton.elim v default, ← hsum]; simp
  · rintro ⟨w, -⟩; exact Subtype.ext (funext fun t ↦ Subsingleton.elim (w t) default)

/-- **Dimension-`1` Shao–Qi–Hu trace formula** (under standard Lean axioms): when `[Unique V]`,
`2 ≤ r`, and `1 ≤ d`,
`A.spectralMoment d = ((r - 1 : ℂ) ^ (Fintype.card V - 1)) * A.shaoQiHuTraceSum d`. -/
theorem spectralMoment_eq_shaoQiHuTraceSum_of_unique {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] [Unique V] (hr : 2 ≤ r) (A : Hypermatrix r V ℂ) {d : ℕ} (hd : 1 ≤ d) :
    A.spectralMoment d = ((r - 1 : ℂ) ^ (Fintype.card V - 1)) * A.shaoQiHuTraceSum d := by
  rw [spectralMoment_of_unique hr A d, Fintype.card_unique, Nat.sub_self, pow_zero, one_mul,
    shaoQiHuTraceSum_def]
  let L₀ : RootedTupleFamily V r d := ⟨fun _ ↦ List.replicate d default, by simp⟩
  rw [Finset.sum_eq_single L₀]
  · have hmult : ∀ u v : V, rootedTupleArcMult L₀ u v = d * (r - 1) := fun u v ↦ by
      rw [rootedTupleArcMult_def, Subsingleton.elim u default, Subsingleton.elim v default]
      simp only [L₀, List.map_replicate, List.sum_replicate, smul_eq_mul]
      congr 1
      exact (congrArg Finset.card (Finset.ext fun t ↦ by simp [Subsingleton.elim _ default])).trans
        (Finset.card_fin _)
    have hfact : rootedTupleArcFactProd L₀ = (d * (r - 1)).factorial := by
      simp [rootedTupleArcFactProd_def, hmult]
    have houtdeg : rootedTupleOutdegFactProd L₀ = (d * (r - 1)).factorial := by
      simp [rootedTupleOutdegFactProd_def, hmult]
    have hwalk : rootedTupleWalkCount L₀ = 1 := by
      rw [rootedTupleWalkCount_def]
      exact @multiArcClosedWalkCount_of_unique V _ (Classical.decEq V) _ _
        (by rw [hmult]; exact Nat.mul_pos hd (by omega))
    have hentry : rootedTupleEntryProd A L₀ = (A default) ^ d := by
      rw [rootedTupleEntryProd_def, Fintype.prod_unique]
      simp only [L₀, List.map_replicate, List.prod_replicate]
      exact congrArg (· ^ d) (congrArg A (Subsingleton.elim _ _))
    have hne : ((d * (r - 1)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfact, houtdeg, div_self hne, one_mul, hwalk, Nat.cast_one, mul_one, hentry]
  · intro L _ hne; exfalso
    refine hne (Subtype.ext (funext fun v ↦ ?_))
    rw [Subsingleton.elim v default]
    exact List.eq_replicate_iff.mpr ⟨by simpa using L.property, fun α _ ↦ Subsingleton.elim α
        default⟩
  · exact fun h ↦ absurd (Finset.mem_univ L₀) h

/-- **Sharpness of `1 ≤ d` at order `r = 2`** (under standard Lean axioms): for any nonempty finite
`V`, `(ofMatrix (0 : Matrix V V ℂ)).spectralMoment 0 = |V| ≠ 0`, whereas `shaoQiHuTraceSum`
vanishes at `d = 0`. -/
theorem spectralMoment_ofMatrix_zero_ne_shaoQiHuTraceSum {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] :
    (ofMatrix (0 : Matrix V V ℂ)).spectralMoment 0 ≠
      ((2 - 1 : ℂ) ^ (Fintype.card V - 1)) * (ofMatrix (0 : Matrix V V ℂ)).shaoQiHuTraceSum 0 := by
  rw [spectralMoment_ofMatrix, pow_zero, Matrix.trace_one, shaoQiHuTraceSum_zero, mul_zero]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- **Sharpness of `1 ≤ d` for arbitrary `r ≥ 2` in dimension `1`** (under standard Lean axioms):
when `[Unique V]` and `2 ≤ r`, `A.spectralMoment 0 = 1 ≠ 0 = (r - 1)^0 * A.shaoQiHuTraceSum 0`. -/
theorem spectralMoment_zero_ne_shaoQiHuTraceSum_of_unique {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] [Unique V] (hr : 2 ≤ r) (A : Hypermatrix r V ℂ) :
    A.spectralMoment 0 ≠
      ((r - 1 : ℂ) ^ (Fintype.card V - 1)) * A.shaoQiHuTraceSum 0 := by
  rw [spectralMoment_of_unique hr A 0, pow_zero, shaoQiHuTraceSum_zero, mul_zero]
  exact one_ne_zero

end BaseCasesAndSharpness

end Hypermatrix
