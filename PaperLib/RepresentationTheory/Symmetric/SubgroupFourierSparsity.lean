module

public import PaperLib.RepresentationTheory.Character.SubgroupProjector
public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import PaperLib.RepresentationTheory.Symmetric.TwoLastStabilizer
public import PaperLib.RepresentationTheory.Symmetric.UnitarySpecht

import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Two-Last Subgroup Projectors, Active Partitions, and Fourier Sparsity on $S_n$

This module establishes the subgroup trivial-projector diagonalization, active-partition
classification, Frobenius dimension accounting, and operator-valued Fourier column and block
sparsity for the two-last point-stabilizer subgroup $S_{n-2} \le S_n$
(`Equiv.Perm.finTwoLastStabilizer n`) acting in the complex Young orthogonal unitary realization
`Nat.Partition.spechtUnitaryRep` and its real counterpart `TauCeti.spechtOrthogonalRep`.

## Main declarations

* `TauCeti.StandardYoungTableau.IsTwoLastTrivial`,
  `TauCeti.StandardYoungTableau.isTwoLastTrivial_def`,
  `TauCeti.StandardYoungTableau.isTwoLastTrivial_iff`,
  `TauCeti.StandardYoungTableau.instDecidablePredIsTwoLastTrivial`: predicate characterizing
  standard Young tableaux of shape $\lambda \vdash n$ whose entries $< n - 2$ all lie in row $0$.
* `Nat.Partition.subgroupTrivialProjector_spechtUnitaryRep_basisFun`,
  `Nat.Partition.toMatrix_subgroupTrivialProjector_spechtUnitaryRep`,
  `Nat.Partition.twoLastAvg_spechtUnitaryRep_basisFun`,
  `Nat.Partition.twoLastAvg_spechtOrthogonalRep_basisFun`: diagonal action of the subgroup trivial
  projector $\tau_{S_{n-2}}(\rho_\lambda)$ in the Young orthogonal basis.
* `Nat.Partition.twoLastActiveSet`, `Nat.Partition.card_twoLastActiveSet`,
  `Nat.Partition.nonempty_twoLastTrivial_iff_mem_twoLastActiveSet`,
  `Nat.Partition.card_twoLastTrivial_indiscrete`,
  `Nat.Partition.card_twoLastTrivial_hookPartition_one`,
  `Nat.Partition.card_twoLastTrivial_schreyerPartition_two`,
  `Nat.Partition.card_twoLastTrivial_hookPartition_two`,
  `Nat.Partition.card_twoLastTrivial_of_not_mem`, `Nat.Partition.sum_card_twoLastTrivial`,
  `Nat.Partition.sum_sq_card_twoLastTrivial`, `Nat.Partition.card_twoLastTrivial_four_benchmark`:
  classification of $\Lambda_n = \{(n), (n - 1, 1), (n - 2, 2), (n - 2, 1, 1)\}$ for $n \ge 4$,
  multiplicities $(1, 2, 1, 1)$ summing to $5$, square sum $7$, and $n = 4$ benchmark counts.
* `Nat.Partition.finrank_spechtUnitaryRep_eq_finrank_spechtModule`,
  `Nat.Partition.frobenius_twoLastActive_dim_identity`,
  `Nat.Partition.sum_finrank_spechtUnitaryRep_mul_card_twoLastTrivial`,
  `Nat.Partition.sum_finrank_spechtUnitaryRep_mul_card_twoLastTrivial_eq_card_quotient`: unitary
  Specht dimensions on $\Lambda_n$ and the Frobenius homogeneous-space dimension identity.
* In `Nat.Partition`,
  `normalizedFourierTransform_spechtUnitaryRep_apply_eq_zero_of_not_isTwoLastTrivial`,
  `toMatrix_normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial`,
  `normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_mem_twoLastActiveSet`,
  `spechtUnitaryRep_fourier_apply_basisFun_eq_zero_of_not_isTwoLastTrivial`,
  `toMatrix_fourierTransform_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial`, and
  `spechtUnitaryRep_fourier_eq_zero_of_not_mem_twoLastActiveSet`: column and irreducible-block
  vanishing of normalized and unnormalized operator-valued Fourier transforms.

## References

* Armando Bellante, Martin Plávala, Alessandro Luongo, *The Generalized Skew Spectrum of
  Graphs*, arXiv:2505.23609 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace MonoidAlgebra

/-! ### 1. Two-Last Trivial Standard Young Tableaux -/

namespace TauCeti.StandardYoungTableau

/-- A standard Young tableau `T` of shape `D(λ)` (`λ ⊢ n`) is *two-last trivial* if every label
$k < n - 2$ (in $0$-based indexing) lies in row $0$ of `T`. -/
def IsTwoLastTrivial {n : ℕ} {lam : n.Partition}
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) : Prop :=
  ∀ k : Fin n, k.val < n - 2 →
    (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val.1 = 0

/-- Defining equation for `TauCeti.StandardYoungTableau.IsTwoLastTrivial`. -/
theorem isTwoLastTrivial_def {n : ℕ} {lam : n.Partition}
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    T.IsTwoLastTrivial =
      (∀ k : Fin n, k.val < n - 2 →
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val.1 = 0) :=
  (rfl)

@[simp, grind =]
theorem isTwoLastTrivial_iff {n : ℕ} {lam : n.Partition}
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    T.IsTwoLastTrivial ↔
      ∀ k : Fin n, k.val < n - 2 →
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val.1 = 0 :=
  Iff.rfl

/-- Decidability of `TauCeti.StandardYoungTableau.IsTwoLastTrivial`. -/
instance instDecidablePredIsTwoLastTrivial {n : ℕ} (lam : n.Partition) :
    DecidablePred (IsTwoLastTrivial (n := n) (lam := lam)) := fun T ↦
  inferInstanceAs (Decidable (∀ k : Fin n, k.val < n - 2 →
    (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val.1 = 0))

end TauCeti.StandardYoungTableau

/-! ### 2. Diagonal Subgroup Projector Theorem in the Young Orthogonal Basis -/

namespace Nat.Partition

open TauCeti PaperLib.Nat.Partition PaperLib.RepresentationTheory.Symmetric

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr (absurd h)

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private theorem mem_ofPartition_indiscrete_iff {m : ℕ} {u : ℕ × ℕ} :
    u ∈ YoungDiagram.ofPartition (indiscrete m) ↔ u.1 = 0 ∧ u.2 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hbot : YoungDiagram.ofPartition (indiscrete 0) = ⊥ :=
      YoungDiagram.ext (Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition _))
    rw [hbot]; simp
  · rw [YoungDiagram.mem_iff_lt_rowLen]
    rcases Nat.eq_zero_or_pos u.1 with hu1 | hu1
    · rw [hu1, YoungDiagram.rowLen_ofPartition, indiscrete_parts hm.ne']; simp
    · rw [YoungDiagram.rowLen_eq_zero_iff.mpr
        ((YoungDiagram.colLen_ofPartition_indiscrete_le_one m).trans hu1)]; omega

private theorem strictMono_fin_eq_id {m : ℕ} (f : Fin m → Fin m) (hf : StrictMono f)
    (j : Fin m) : f j = j := by
  have hle : ∀ i : ℕ, ∀ hi : i < m, i ≤ (f ⟨i, hi⟩).val := fun i hi ↦ by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi' : i < m := by omega
      have hlt : (f ⟨i, hi'⟩).val < (f ⟨i + 1, hi⟩).val :=
          hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      have := ih hi'; omega
  have hge : ∀ k : ℕ, ∀ x : Fin m, x.val + k < m → (f x).val + k < m := fun k ↦ by
    induction k with
    | zero => intro x _; exact (f x).isLt
    | succ k ih =>
      intro x hx; have hx1 : x.val + 1 < m := by omega
      have hlt : (f x).val < (f ⟨x.val + 1, hx1⟩).val :=
          hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self x.val))
      have hk : (f ⟨x.val + 1, hx1⟩).val + k < m := ih ⟨x.val + 1, hx1⟩ (by dsimp; omega)
      omega
  have h1 : j.val ≤ (f j).val := hle j.val j.isLt
  have h2 : (f j).val + (m - 1 - j.val) < m := hge (m - 1 - j.val) j (by omega)
  exact Fin.ext (by omega)

private theorem row_zero_of_isTwoLastTrivial {m : ℕ} (lam : (m + 2).Partition)
    {T : StandardYoungTableau (YoungDiagram.ofPartition lam)} (hT : T.IsTwoLastTrivial)
    (j : ℕ) (hj : j < m) :
    ∃ hmem : (0, j) ∈ YoungDiagram.ofPartition lam, (T ⟨(0, j), hmem⟩).val = j := by
  let D := YoungDiagram.ofPartition lam
  have hDcard : D.card = m + 2 := YoungDiagram.card_ofPartition lam
  let S₀ : Finset (Fin D.card) := Finset.univ.filter fun x : Fin D.card ↦ x.val < m
  have hS₀_card : S₀.card = m := by
    rw [← Finset.card_range m]
    refine Finset.card_bij (fun x _ ↦ x.val)
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, by rw [Finset.mem_range] at hi; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
  have hS₀_row : ∀ x ∈ S₀, (T.toTableau.symm x).val.1 = 0 := fun x hx ↦ by
    have hxm : x.val < m := (Finset.mem_filter.mp hx).2
    simpa [show Fin.cast hDcard.symm ⟨x.val, by omega⟩ = x from Fin.ext rfl] using
      hT ⟨x.val, by omega⟩ hxm
  let C₀ : Finset ℕ := S₀.image fun x ↦ (T.toTableau.symm x).val.2
  have hC₀_card : C₀.card = m := by
    rw [← hS₀_card]
    exact Finset.card_image_of_injOn fun x hx y hy hxy ↦ T.toTableau.symm.injective
      (Subtype.ext (Prod.ext ((hS₀_row x hx).trans (hS₀_row y hy).symm) hxy))
  have hC₀_down : ∀ a b : ℕ, a ≤ b → b ∈ C₀ → a ∈ C₀ := fun a b hab hb ↦ by
    obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hb
    have hb_cell : (T.toTableau.symm x).val = (0, b) := Prod.ext (hS₀_row x hx) hxb
    have hbD : (0, b) ∈ D := hb_cell ▸ (T.toTableau.symm x).property
    have haD : (0, a) ∈ D := D.up_left_mem le_rfl hab hbD
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb
    · have hrow : (T ⟨(0, a), haD⟩).val < (T ⟨(0, b), hbD⟩).val := T.row_strict hlt hbD
      have hsub : (⟨(0, b), hbD⟩ : ↥D.cells) = T.toTableau.symm x := Subtype.ext hb_cell.symm
      have happ : (T ⟨(0, b), hbD⟩).val = x.val := by
        rw [hsub]; exact congrArg Fin.val (T.toTableau.apply_symm_apply x)
      have hxm : x.val < m := (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨T ⟨(0, a), haD⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      rw [← T.coe_toTableau, T.toTableau.symm_apply_apply]
  have hC₀_eq : C₀ = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le (fun b hb ↦ Finset.mem_range.mpr ?_)
      (by simp [hC₀_card])
    by_contra hnb
    have hc := Finset.card_le_card (s := Finset.range (m + 1)) (t := C₀) fun a ha ↦
      hC₀_down a b (by rw [Finset.mem_range] at ha; omega) hb
    rw [Finset.card_range, hC₀_card] at hc; omega
  have hj_mem : ∀ i : ℕ, i < m → ∃ hiD : (0, i) ∈ D, (T ⟨(0, i), hiD⟩).val < m := fun i hi ↦ by
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp (hC₀_eq ▸ Finset.mem_range.mpr hi)
    have hcell : (T.toTableau.symm x).val = (0, i) := Prod.ext (hS₀_row x hx) hxi
    have hiD : (0, i) ∈ D := hcell ▸ (T.toTableau.symm x).property
    refine ⟨hiD, ?_⟩
    have hsub : (⟨(0, i), hiD⟩ : ↥D.cells) = T.toTableau.symm x := Subtype.ext hcell.symm
    have happ : (T (T.toTableau.symm x)).val = x.val :=
      congrArg Fin.val (T.toTableau.apply_symm_apply x)
    rw [hsub, happ]; exact (Finset.mem_filter.mp hx).2
  let f : Fin m → Fin m := fun i ↦
    ⟨(T ⟨(0, i.val), (hj_mem i.val i.isLt).1⟩).val, (hj_mem i.val i.isLt).2⟩
  exact ⟨(hj_mem j hj).1, congrArg Fin.val (strictMono_fin_eq_id f
    (fun i₁ i₂ hi ↦ T.row_strict (Fin.mk_lt_mk.mp hi) (hj_mem i₂.val i₂.isLt).1) ⟨j, hj⟩)⟩

private def toIntermediatePartition {m : ℕ} (lam : (m + 2).Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (hT : T.IsTwoLastTrivial) :
    {ν : (m + 1).Partition //
      YoungDiagram.ofPartition (indiscrete m) ≤ YoungDiagram.ofPartition ν ∧
        YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition lam} :=
  let D := YoungDiagram.ofPartition lam
  have hDcard : D.card = m + 2 := YoungDiagram.card_ofPartition lam
  have hDpos : 0 < D.card := by omega
  let c := T.maxCell hDpos
  let hc : D.IsCorner c := T.isCorner_maxCell hDpos
  have hcard1 : (D.erase c).card = m + 1 := by have := hc.card_erase; omega
  let ν : (m + 1).Partition := (D.erase c).toPartition hcard1
  have hν_eq : YoungDiagram.ofPartition ν = D.erase c :=
    YoungDiagram.ofPartition_toPartition hcard1
  ⟨ν, fun ⟨u1, u2⟩ hu ↦ by
      rw [mem_ofPartition_indiscrete_iff] at hu; rcases hu with ⟨rfl, hj⟩
      obtain ⟨hjD, hjval⟩ := row_zero_of_isTwoLastTrivial lam hT u2 hj
      have hne : (0, u2) ≠ c := fun heq ↦ by
        have hmax := T.apply_maxCell hDpos
        rw [← show (⟨(0, u2), hjD⟩ : ↥D.cells) = ⟨c, hc.mem⟩ from Subtype.ext heq,
          hjval, hDcard] at hmax; omega
      rw [hν_eq]; exact hc.mem_erase_iff.mpr ⟨hjD, hne⟩,
    hν_eq ▸ YoungDiagram.erase_le D c⟩

private structure TwoLastSplitData (m : ℕ) (D E : YoungDiagram) where
  c : ℕ × ℕ
  hc : D.IsCorner c
  hE : E = D.erase c
  c₂ : ℕ × ℕ
  hc₂E : c₂ ∈ E
  hc₂notI : c₂ ∉ YoungDiagram.ofPartition (indiscrete m)
  hc₂ne : c₂ ≠ c
  hc₂D : c₂ ∈ D
  hcases : ∀ u ∈ D, u = c ∨ u = c₂ ∨ u ∈ YoungDiagram.ofPartition (indiscrete m)
  hImem : ∀ j < m, (0, j) ∈ D ∧ (0, j) ≠ c ∧ (0, j) ≠ c₂

private noncomputable def mkTwoLastSplitData {m : ℕ} {D E : YoungDiagram}
    (hDcard : D.card = m + 2) (hEcard : E.card = m + 1)
    (h1 : YoungDiagram.ofPartition (indiscrete m) ≤ E) (h2 : E ≤ D) :
    TwoLastSplitData m D E :=
  let I := YoungDiagram.ofPartition (indiscrete m)
  have hIcard : I.card = m := YoungDiagram.card_ofPartition (indiscrete m)
  have hex : ∃ c ∈ D.corners, E = D.erase c :=
    ((YoungDiagram.le_iff_existsUnique_corner_erase
      (by omega : D.card = E.card + 1)).mp h2).exists
  let c := Classical.choose hex
  have hc_spec := Classical.choose_spec hex
  have hc_corner : D.IsCorner c := YoungDiagram.mem_corners.mp hc_spec.1
  have hE_eq : E = D.erase c := hc_spec.2
  have hdiff_card : (E.cells \ I.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset h1]; change E.card - I.card = 1; omega
  let c₂ := Classical.choose (Finset.card_eq_one.mp hdiff_card)
  have hc₂_eq : E.cells \ I.cells = {c₂} :=
    Classical.choose_spec (Finset.card_eq_one.mp hdiff_card)
  have hc₂_mem_diff : c₂ ∈ E.cells \ I.cells := hc₂_eq ▸ Finset.mem_singleton_self c₂
  have hc₂_E : c₂ ∈ E := (Finset.mem_sdiff.mp hc₂_mem_diff).1
  have hc₂_notI : c₂ ∉ I := (Finset.mem_sdiff.mp hc₂_mem_diff).2
  { c := c, hc := hc_corner, hE := hE_eq, c₂ := c₂, hc₂E := hc₂_E, hc₂notI := hc₂_notI,
    hc₂ne := (hc_corner.mem_erase_iff.mp (hE_eq ▸ hc₂_E)).2, hc₂D := h2 hc₂_E,
    hcases := fun u huD ↦ by
      by_cases huc : u = c
      · exact .inl huc
      · have huE : u ∈ E := hE_eq ▸ hc_corner.mem_erase_iff.mpr ⟨huD, huc⟩
        by_cases huI : u ∈ I
        · exact .inr (.inr huI)
        · have hudiff : u ∈ E.cells \ I.cells := Finset.mem_sdiff.mpr ⟨huE, huI⟩
          rw [hc₂_eq, Finset.mem_singleton] at hudiff; exact .inr (.inl hudiff),
    hImem := fun j hj ↦ by
      have hjI : (0, j) ∈ I := mem_ofPartition_indiscrete_iff.mpr ⟨rfl, hj⟩
      have hjE : (0, j) ∈ E := h1 hjI
      exact ⟨h2 hjE, (hc_corner.mem_erase_iff.mp (hE_eq ▸ hjE)).2,
        fun h ↦ hc₂_notI (h ▸ hjI)⟩ }

private noncomputable def twoLastTrivialTableau {m : ℕ} {D E : YoungDiagram}
    (hDcard : D.card = m + 2) (sd : TwoLastSplitData m D E) : StandardYoungTableau D where
  toTableau :=
    { toFun := fun u ↦
        ⟨if u.val = sd.c then m + 1 else if u.val = sd.c₂ then m else u.val.2, by
          split_ifs with h1 h2
          · omega
          · omega
          · rcases sd.hcases u.val u.property with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact (mem_ofPartition_indiscrete_iff.mp h).2.trans (by omega)⟩
      invFun := fun k ↦
        ⟨if k.val = m + 1 then sd.c else if k.val = m then sd.c₂ else (0, k.val), by
          split_ifs with h1 h2
          · exact sd.hc.mem
          · exact sd.hc₂D
          · exact (sd.hImem k.val (by omega)).1⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        rcases sd.hcases u.val u.property with h | h | h
        · simp [h]
        · simp [h, sd.hc₂ne]
        · obtain ⟨hu0, hum⟩ := mem_ofPartition_indiscrete_iff.mp h
          obtain ⟨_, hnec, hnec2⟩ := sd.hImem u.val.2 hum
          have hu_eq : u.val = (0, u.val.2) := Prod.ext hu0 rfl
          refine Eq.trans ?_ hu_eq.symm
          simp [show u.val ≠ sd.c from hu_eq ▸ hnec, show u.val ≠ sd.c₂ from hu_eq ▸ hnec2,
            show u.val.2 ≠ m + 1 by omega, show u.val.2 ≠ m by omega]
      right_inv := fun k ↦ by
        apply Fin.ext
        by_cases hk1 : k.val = m + 1
        · simp [hk1]
        · by_cases hk2 : k.val = m
          · simp [hk2, sd.hc₂ne]
          · obtain ⟨_, hnec, hnec2⟩ := sd.hImem k.val (by omega)
            simp [hk1, hk2, hnec, hnec2] }
  row_strict' {i j₁ j₂} hj hmem := by
    have hj1D : (i, j₁) ∈ D := D.up_left_mem le_rfl hj.le hmem
    have h1c : (i, j₁) ≠ sd.c := fun h ↦ sd.hc.right_notMem (by
      rw [← congrArg Prod.fst h, ← congrArg Prod.snd h]
      exact D.up_left_mem le_rfl (by omega : j₁ + 1 ≤ j₂) hmem)
    simp only [Fin.lt_def, Equiv.coe_fn_mk, ite_false_eq h1c]
    split_ifs with h3 h4 h5
    · omega
    · have := congrArg Prod.snd (h3.trans h5.symm); omega
    · rcases sd.hcases (i, j₂) hmem with h | h | h
      · exact absurd h h4
      · exact absurd h h5
      · obtain ⟨rfl, hj2m⟩ := mem_ofPartition_indiscrete_iff.mp h
        exact absurd (h3 ▸ mem_ofPartition_indiscrete_iff.mpr ⟨rfl, hj.trans hj2m⟩) sd.hc₂notI
    · have := (mem_ofPartition_indiscrete_iff.mp
        ((sd.hcases (i, j₁) hj1D).resolve_left h1c |>.resolve_left h3)).2; omega
    · exact (mem_ofPartition_indiscrete_iff.mp
        ((sd.hcases (i, j₁) hj1D).resolve_left h1c |>.resolve_left h3)).2
    · exact hj
  col_strict' {i₁ i₂ j} hi hmem := by
    have hi1D : (i₁, j) ∈ D := D.up_left_mem hi.le le_rfl hmem
    have h1c : (i₁, j) ≠ sd.c := fun h ↦ sd.hc.below_notMem (by
      rw [← congrArg Prod.fst h, ← congrArg Prod.snd h]
      exact D.up_left_mem (by omega : i₁ + 1 ≤ i₂) le_rfl hmem)
    simp only [Fin.lt_def, Equiv.coe_fn_mk, ite_false_eq h1c]
    split_ifs with h3 h4 h5 h6 h7
    · omega
    · have := congrArg Prod.fst (h3.trans h5.symm); omega
    · have := (mem_ofPartition_indiscrete_iff.mp
        ((sd.hcases (i₂, j) hmem).resolve_left h4 |>.resolve_left h5)).1; omega
    · have := (mem_ofPartition_indiscrete_iff.mp
        ((sd.hcases (i₁, j) hi1D).resolve_left h1c |>.resolve_left h3)).2; omega
    · exact (mem_ofPartition_indiscrete_iff.mp
        ((sd.hcases (i₁, j) hi1D).resolve_left h1c |>.resolve_left h3)).2
    · have := (mem_ofPartition_indiscrete_iff.mp
        ((sd.hcases (i₂, j) hmem).resolve_left h6 |>.resolve_left h7)).1; omega

private noncomputable def twoLastTrivialEquivIntermediate {m : ℕ} (lam : (m + 2).Partition) :
    {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ≃
      {ν : (m + 1).Partition //
        YoungDiagram.ofPartition (indiscrete m) ≤ YoungDiagram.ofPartition ν ∧
          YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition lam} where
  toFun
    | ⟨T, hT⟩ => toIntermediatePartition lam T hT
  invFun
    | ⟨ν, h1, h2⟩ =>
      let D := YoungDiagram.ofPartition lam
      have hDcard : D.card = m + 2 := YoungDiagram.card_ofPartition lam
      let sd := mkTwoLastSplitData hDcard (YoungDiagram.card_ofPartition ν) h1 h2
      ⟨twoLastTrivialTableau hDcard sd, by
        rw [StandardYoungTableau.isTwoLastTrivial_iff]; intro k hk
        have hne1 : (Fin.cast hDcard.symm k).val ≠ m + 1 := by simp; omega
        have hne2 : (Fin.cast hDcard.symm k).val ≠ m := by simp; omega
        change (if (Fin.cast hDcard.symm k).val = m + 1 then sd.c
          else if (Fin.cast hDcard.symm k).val = m then sd.c₂
          else (0, (Fin.cast hDcard.symm k).val)).1 = 0
        rw [ite_false_eq hne1, ite_false_eq hne2]⟩
  left_inv := by
    rintro ⟨T, hT⟩; apply Subtype.ext; apply DFunLike.ext; intro u; dsimp only
    let D := YoungDiagram.ofPartition lam
    have hDcard : D.card = m + 2 := YoungDiagram.card_ofPartition lam
    have hDpos : 0 < D.card := by omega
    let res := toIntermediatePartition lam T hT
    let sd := mkTwoLastSplitData hDcard
        (YoungDiagram.card_ofPartition res.val) res.property.1 res.property.2
    have huniq := (YoungDiagram.le_iff_existsUnique_corner_erase
      (by rw [hDcard, YoungDiagram.card_ofPartition])).mp res.property.2
    have hν_eq : YoungDiagram.ofPartition res.val = D.erase (T.maxCell hDpos) :=
      YoungDiagram.ofPartition_toPartition (by
        have hc := (T.isCorner_maxCell (μ := YoungDiagram.ofPartition lam) hDpos).card_erase
        rw [YoungDiagram.card_ofPartition] at hc; omega)
    have hsd_c : sd.c = T.maxCell hDpos :=
      huniq.unique ⟨YoungDiagram.mem_corners.mpr sd.hc, sd.hE⟩
        ⟨YoungDiagram.mem_corners.mpr (T.isCorner_maxCell hDpos), hν_eq⟩
    apply Fin.ext
    change (if u.val = sd.c then m + 1 else if u.val = sd.c₂ then m else u.val.2) = (T u).val
    simp only [hsd_c]
    by_cases huc : u.val = T.maxCell hDpos
    · rw [ite_true_eq huc, show u = ⟨T.maxCell hDpos, (T.isCorner_maxCell hDpos).mem⟩ from
        Subtype.ext huc]
      have hmc := T.apply_maxCell hDpos; omega
    · rw [ite_false_eq huc]
      by_cases huc₂ : u.val = sd.c₂
      · rw [ite_true_eq huc₂, show u = ⟨sd.c₂, sd.hc₂D⟩ from Subtype.ext huc₂]
        have hlt1 : (T ⟨sd.c₂, sd.hc₂D⟩).val ≠ m + 1 := fun h ↦ by
          have hmc := T.apply_maxCell hDpos
          have heq := T.injective (Fin.ext (by omega :
            (T ⟨sd.c₂, sd.hc₂D⟩).val = (T ⟨T.maxCell hDpos, (T.isCorner_maxCell hDpos).mem⟩).val))
          exact sd.hc₂ne (hsd_c ▸ congrArg Subtype.val heq)
        have hlt2 : ¬ (T ⟨sd.c₂, sd.hc₂D⟩).val < m := fun h ↦ by
          obtain ⟨hjD, hjval⟩ := row_zero_of_isTwoLastTrivial lam hT (T ⟨sd.c₂, sd.hc₂D⟩).val h
          have hc2_eq : sd.c₂ = (0, (T ⟨sd.c₂, sd.hc₂D⟩).val) :=
            (congrArg Subtype.val (T.injective (Fin.ext hjval))).symm
          have hc2I : (0, (T ⟨sd.c₂, sd.hc₂D⟩).val) ∈ YoungDiagram.ofPartition (indiscrete m) :=
            mem_ofPartition_indiscrete_iff.mpr ⟨rfl, h⟩
          rw [← hc2_eq] at hc2I; exact sd.hc₂notI hc2I
        have hlt3 := (T ⟨sd.c₂, sd.hc₂D⟩).isLt.trans_eq (YoungDiagram.card_ofPartition lam)
        omega
      · rw [ite_false_eq huc₂]
        have huI : u.val ∈ YoungDiagram.ofPartition (indiscrete m) := by
          rcases sd.hcases u.val u.property with h | h | h
          · exact absurd (h.trans hsd_c) huc
          · exact absurd h huc₂
          · exact h
        obtain ⟨hu0, huj⟩ := mem_ofPartition_indiscrete_iff.mp huI
        obtain ⟨hjD, hjval⟩ := row_zero_of_isTwoLastTrivial lam hT u.val.2 huj
        rw [show u = ⟨(0, u.val.2), hjD⟩ from Subtype.ext (Prod.ext hu0 rfl), hjval]
  right_inv := by
    rintro ⟨ν, h1, h2⟩; apply Subtype.ext; apply YoungDiagram.ofPartition_injective
    dsimp only [toIntermediatePartition]
    set D := YoungDiagram.ofPartition lam
    have hDcard : D.card = m + 2 := YoungDiagram.card_ofPartition lam
    have hDpos : 0 < D.card := by omega
    let sd := mkTwoLastSplitData hDcard (YoungDiagram.card_ofPartition ν) h1 h2
    let S := twoLastTrivialTableau hDcard sd
    have hcard1 : (D.erase (S.maxCell hDpos)).card = m + 1 := by
      have := (S.isCorner_maxCell hDpos).card_erase; omega
    rw [YoungDiagram.ofPartition_toPartition hcard1]
    have hmax : S.maxCell hDpos = sd.c := by
      have hval : (S ⟨sd.c, sd.hc.mem⟩).val = m + 1 := by
        dsimp only [S, twoLastTrivialTableau]; exact ite_true_eq rfl
      have hmc := S.apply_maxCell hDpos
      have hinj : (⟨sd.c, sd.hc.mem⟩ : ↥D.cells) =
          ⟨S.maxCell hDpos, (S.isCorner_maxCell hDpos).mem⟩ :=
        S.injective (Fin.ext (by omega))
      exact (congrArg Subtype.val hinj).symm
    rw [hmax, ← sd.hE]

private theorem subgroupTrivialProjector_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial
    {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (T' : StandardYoungTableau (YoungDiagram.ofPartition lam)) (hnot : ¬ T'.IsTwoLastTrivial) :
    Representation.subgroupTrivialProjector lam.spechtUnitaryRep
        (Equiv.Perm.finTwoLastStabilizer n)
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T') =
      0 := by
  classical
  let D := YoungDiagram.ofPartition lam; let κ := StandardYoungTableau D
  let b := EuclideanSpace.basisFun κ ℂ; let ρ := lam.spechtUnitaryRep
  let H := Equiv.Perm.finTwoLastStabilizer n
  let P := Representation.subgroupTrivialProjector ρ H
  change P (b T') = 0
  rw [StandardYoungTableau.isTwoLastTrivial_iff] at hnot; push Not at hnot
  obtain ⟨k, hklt, hkrow⟩ := hnot
  have hDcard : D.card = n := YoungDiagram.card_ofPartition lam
  have hmD : ∀ m, m < n → m < D.card := fun _ hm ↦ by omega
  let Q : ℕ → Prop := fun m ↦ ∃ hm : m < n, (T'.toTableau.symm ⟨m, hmD m hm⟩).val.1 ≠ 0
  have hk_cast : (⟨k.val, hmD k.val k.isLt⟩ : Fin D.card) = Fin.cast hDcard.symm k := Fin.ext rfl
  have hQex : ∃ m, Q m := ⟨k.val, k.isLt, by rwa [hk_cast]⟩
  let k₀ := Nat.find hQex
  have hk₀_spec : Q k₀ := Nat.find_spec hQex
  have hk₀_min : ∀ m < k₀, ¬ Q m := fun m hm ↦ Nat.find_min hQex hm
  have hk₀_le : k₀ ≤ k.val := Nat.find_min' hQex ⟨k.isLt, by rwa [hk_cast]⟩
  let c : ↥D.cells := T'.toTableau.symm ⟨k₀, hmD k₀ hk₀_spec.1⟩
  have hTc : (T' c).val = k₀ :=
    congrArg Fin.val (T'.toTableau.apply_symm_apply ⟨k₀, hmD k₀ hk₀_spec.1⟩)
  have hmin_step : ∀ u : ↥D.cells, (T' u).val < k₀ → u.val.1 = 0 := fun u hu ↦ by
    by_contra hnz
    have hlt_n : (T' u).val < n := lt_trans hu hk₀_spec.1
    let mFin : Fin D.card := ⟨(T' u).val, hmD (T' u).val hlt_n⟩
    have hsymm : T'.toTableau.symm mFin = u := T'.toTableau.symm_apply_eq.mpr (Fin.ext rfl)
    exact hk₀_min (T' u).val hu ⟨hlt_n, by rwa [hsymm]⟩
  have hc_row : c.val.1 = 1 := by
    have hpos : 1 ≤ c.val.1 := Nat.one_le_iff_ne_zero.mpr hk₀_spec.2
    by_contra hne1
    have hc'D : (c.val.1 - 1, c.val.2) ∈ D :=
        D.up_left_mem (by omega : c.val.1 - 1 ≤ c.val.1) le_rfl c.property
    have h0 := hmin_step ⟨(c.val.1 - 1, c.val.2), hc'D⟩
      (hTc ▸ T'.col_strict (by omega : c.val.1 - 1 < c.val.1) c.property)
    dsimp only at h0; omega
  have hc_col : c.val.2 = 0 := by
    by_contra hne0
    have hc''D : (c.val.1, c.val.2 - 1) ∈ D :=
      D.up_left_mem le_rfl (by omega : c.val.2 - 1 ≤ c.val.2) c.property
    have h0 := hmin_step ⟨(c.val.1, c.val.2 - 1), hc''D⟩
      (hTc ▸ T'.row_strict (by omega : c.val.2 - 1 < c.val.2) c.property)
    dsimp only at h0; omega
  let k₀Fin : Fin n := ⟨k₀, hk₀_spec.1⟩
  have hJM := spechtUnitaryRep_asAlgebraHom_jucysMurphy_basisFun lam T' k₀Fin
  have hcell_eq : (T'.toTableau.symm (Fin.cast hDcard.symm k₀Fin)).val = (1, 0) := by
    rw [show Fin.cast hDcard.symm k₀Fin = ⟨k₀, hDcard ▸ hk₀_spec.1⟩ from Fin.ext rfl]
    exact Prod.ext hc_row hc_col
  rw [hcell_eq, show (YoungDiagram.cellContent (1, 0) : ℂ) = -1 by
    simp [YoungDiagram.cellContent_def]] at hJM
  have hPJM := congrArg P hJM
  rw [map_smul, Equiv.Perm.jucysMurphy_def, map_sum, LinearMap.sum_apply, map_sum] at hPJM
  have hterm : ∀ i ∈ Finset.univ.filter (· < k₀Fin),
      P (ρ.asAlgebraHom (MonoidAlgebra.single (Equiv.swap i k₀Fin) (1 : ℂ)) (b T')) =
        P (b T') := fun i hi ↦ by
    rw [Representation.asAlgebraHom_single, one_smul]
    have hilt : i.val < k₀ := Fin.lt_def.mp (Finset.mem_filter.mp hi).2
    have hmemH : Equiv.swap i k₀Fin ∈ H :=
      (Equiv.Perm.mem_finTwoLastStabilizer_iff_of_two_le hn).mpr
        ⟨Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff, k₀Fin]; omega),
         Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff, k₀Fin]; omega)⟩
    have hcomp := LinearMap.congr_fun
      (Representation.subgroupTrivialProjector_comp_rep ρ H ⟨Equiv.swap i k₀Fin, hmemH⟩) (b T')
    rwa [LinearMap.comp_apply] at hcomp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at hPJM
  have hne : (((Finset.univ.filter (· < k₀Fin)).card : ℂ) + 1) ≠ 0 := by norm_cast
  have hzero_smul : (((Finset.univ.filter (· < k₀Fin)).card : ℂ) + 1) • P (b T') = 0 := by
    rw [add_smul, one_smul, hPJM, neg_one_smul, neg_add_cancel]
  exact (smul_eq_zero.mp hzero_smul).resolve_left hne

/-- **Diagonal subgroup projector theorem (unitary projector form)**: the subgroup trivial
projector `Representation.subgroupTrivialProjector lam.spechtUnitaryRep
(Equiv.Perm.finTwoLastStabilizer n)` acts diagonally in the standard orthonormal basis
`EuclideanSpace.basisFun _ ℂ`, fixing `e_T` when `T.IsTwoLastTrivial` and annihilating `e_T`
otherwise. -/
theorem subgroupTrivialProjector_spechtUnitaryRep_basisFun {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    Representation.subgroupTrivialProjector lam.spechtUnitaryRep
        (Equiv.Perm.finTwoLastStabilizer n)
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T) =
      if T.IsTwoLastTrivial then
        EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T
      else 0 := by
  classical
  let D := YoungDiagram.ofPartition lam; let κ := StandardYoungTableau D
  let E := EuclideanSpace ℂ κ; let b := EuclideanSpace.basisFun κ ℂ
  let ρ := lam.spechtUnitaryRep; let H := Equiv.Perm.finTwoLastStabilizer n
  let P := Representation.subgroupTrivialProjector ρ H
  rcases lt_or_ge n 2 with hn2 | hn
  · have hT : T.IsTwoLastTrivial := fun k hk ↦ by omega
    rw [ite_true_eq hT]
    refine (Representation.subgroupTrivialProjector_apply_eq_self_iff ρ H (b T)).mpr fun h ↦ ?_
    have hh1 : h.val = 1 := Equiv.Perm.ext fun x ↦
      Fin.ext (by have := x.isLt; have := (h.val x).isLt; omega)
    rw [hh1, map_one, Module.End.one_eq_id, LinearMap.id_apply]
  · by_cases hT : T.IsTwoLastTrivial
    · rw [ite_true_eq hT]
      change P (b T) = b T
      have hP_symm : P.IsSymmetric :=
        (Representation.isSymmetricProjection_subgroupTrivialProjector ρ H
          (spechtUnitaryRep_isUnitary lam)).isSymmetric
      let W : Submodule ℂ E :=
        Submodule.span ℂ (Set.range fun T' : {T' : κ // T'.IsTwoLastTrivial} ↦ b T'.val)
      have hrange_le : LinearMap.range P ≤ W := by
        rintro y ⟨x, rfl⟩; rw [← b.sum_repr' (P x)]
        refine Submodule.sum_mem W fun T' _ ↦ ?_
        by_cases hT' : T'.IsTwoLastTrivial
        · exact Submodule.smul_mem W _ (Submodule.subset_span ⟨⟨T', hT'⟩, rfl⟩)
        · have h0 : ⟪b T', P x⟫_ℂ = 0 := by
            rw [← hP_symm (b T') x,
              subgroupTrivialProjector_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial
                hn lam T' hT', inner_zero_left]
          rw [h0, zero_smul]; exact W.zero_mem
      have hfin_W : Module.finrank ℂ W = Fintype.card {T' : κ // T'.IsTwoLastTrivial} :=
        finrank_span_eq_card (b.toBasis.linearIndependent.comp Subtype.val Subtype.coe_injective)
      have hfin_range : Module.finrank ℂ (LinearMap.range P) =
          Fintype.card {T' : κ // T'.IsTwoLastTrivial} := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Representation.range_subgroupTrivialProjector_eq_invariants]
        let hom := (Equiv.Perm.finCastSuccHom (m + 1)).comp (Equiv.Perm.finCastSuccHom m)
        let eH := Equiv.Perm.finCastSuccTwoEquiv (m + 2) hn
        have hsub_apply : ∀ σ : Equiv.Perm (Fin m),
            (eH σ : Equiv.Perm (Fin (m + 2))) = hom σ := fun σ ↦ by
          have h := DFunLike.congr_fun (Equiv.Perm.subtype_comp_finCastSuccTwoEquiv (m + 2) hn) σ
          rwa [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_ofClass,
            Equiv.Perm.finCastSuccTwoHom_eq_comp_finCastSuccHom m] at h
        have hcomp_eq : Representation.invariants (ρ.comp H.subtype) =
            Representation.invariants (ρ.comp hom) := by
          ext y; simp only [Representation.mem_invariants]
          refine ⟨fun hy σ ↦ ?_, fun hy h ↦ ?_⟩
          · change ρ (hom σ) y = y; rw [← hsub_apply σ]; exact hy (eH σ)
          · change ρ h.val y = y
            have hh : h.val = (eH (eH.symm h)).val := by simp
            rw [hh, hsub_apply]; exact hy (eH.symm h)
        rw [hcomp_eq]
        obtain ⟨eℂ⟩ := nonempty_equiv_spechtUnitaryRep lam
        let eInv : Representation.invariants (ρ.comp hom) ≃ₗ[ℂ]
            Representation.invariants ((spechtModuleℂ lam).ρ.comp hom) :=
          { toFun := fun x ↦ ⟨eℂ x.val, fun σ ↦
              (LinearMap.congr_fun (eℂ.isIntertwining' (hom σ)).symm x.val).trans
                (congrArg eℂ (x.property σ))⟩
            invFun := fun y ↦ ⟨eℂ.symm y.val, fun σ ↦
              (LinearMap.congr_fun (eℂ.symm.isIntertwining' (hom σ)).symm y.val).trans
                (congrArg eℂ.symm (y.property σ))⟩
            left_inv := fun x ↦ Subtype.ext (eℂ.symm_apply_apply x.val)
            right_inv := fun y ↦ Subtype.ext (eℂ.apply_symm_apply y.val)
            map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add eℂ x₁.val x₂.val)
            map_smul' := fun r x ↦ Subtype.ext (map_smul eℂ r x.val) }
        rw [eInv.finrank_eq]
        let X : FDRep ℂ (Equiv.Perm (Fin m)) :=
          (Action.res (FGModuleCat ℂ) hom).obj (spechtModuleℂ lam)
        change Module.finrank ℂ (Representation.invariants X.ρ) = _
        let Triv : FDRep ℂ (Equiv.Perm (Fin m)) := spechtModuleℂ (indiscrete m)
        have hTriv_dim : Module.finrank ℂ Triv = 1 := by
          rw [finrank_spechtModuleℂ, finrank_spechtModule_indiscrete]
        have hTriv_act : ∀ (σ : Equiv.Perm (Fin m)) (u : Triv), Triv.ρ σ u = u := by
          suffices ∀ Y : FDRep ℂ (Equiv.Perm (Fin m)),
              Y = FDRep.of (Representation.baseChange ℂ
                (spechtModule (R := ℚ) (indiscrete m)).ρ) →
              ∀ (σ : Equiv.Perm (Fin m)) (u : Y), Y.ρ σ u = u from this Triv (spechtModuleℂ_def _)
          rintro _ rfl σ u
          change (Representation.baseChange ℂ (spechtModule (R := ℚ) (indiscrete m)).ρ σ) u = u
          rw [Representation.baseChange_apply, spechtModule_indiscrete_ρ_eq_trivial m]
          exact LinearMap.congr_fun (LinearMap.baseChange_id (R := ℚ) (A := ℂ)
            (M := (spechtModule (R := ℚ) (indiscrete m)).V)) u
        let b₀ : Module.Basis (Fin 1) ℂ Triv :=
          (Module.finBasis ℂ Triv).reindex (finCongr hTriv_dim)
        let eRep : (Triv ⟶ X) ≃ₗ[ℂ] Representation.IntertwiningMap Triv.ρ X.ρ :=
          (FDRep.forget₂HomLinearEquiv Triv X).symm.trans (Rep.homLinearEquiv _ _)
        let eIntInv : Representation.IntertwiningMap Triv.ρ X.ρ ≃ₗ[ℂ]
            Representation.invariants X.ρ :=
          { toFun := fun f ↦ ⟨f (b₀ 0), fun σ ↦ by
              have h1 := LinearMap.congr_fun (f.isIntertwining' σ) (b₀ 0)
              rw [LinearMap.comp_apply, LinearMap.comp_apply, hTriv_act σ (b₀ 0)] at h1
              exact h1.symm⟩
            invFun := fun y ↦
              { toFun := fun u ↦ b₀.repr u 0 • y.val
                map_add' := fun u₁ u₂ ↦ by simp [add_smul]
                map_smul' := fun r u ↦ by simp [smul_smul]
                isIntertwining' := fun σ ↦ LinearMap.ext fun u ↦ by
                  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [hTriv_act σ u, map_smul, y.property σ] }
            left_inv := fun f ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun u ↦ by
              have hu : b₀.repr u 0 • b₀ 0 = u := by simpa [Fin.sum_univ_one] using b₀.sum_repr u
              change b₀.repr u 0 • f (b₀ 0) = f u; rw [← map_smul, hu])
            right_inv := fun y ↦ Subtype.ext <| by simp
            map_add' := fun _ _ ↦ by ext; rfl
            map_smul' := fun _ _ ↦ by ext; rfl }
        rw [← (eRep.trans eIntInv).finrank_eq]
        have hchar : X.character = ∑ mu : m.Partition,
            (Finset.univ.filter fun ν : (m + 1).Partition ↦
              YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition lam ∧
                YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition ν).card •
            (spechtModuleℂ mu).character := by
          ext σ
          have hXσ : X.character σ = (spechtModuleℂ lam).character
              (Equiv.Perm.finCastSuccHom (m + 1) (Equiv.Perm.finCastSuccHom m σ)) :=
            (FDRep.character_actionRes
              ((Action.res (FGModuleCat ℂ) (Equiv.Perm.finCastSuccHom (m + 1))).obj
                (spechtModuleℂ lam)) (Equiv.Perm.finCastSuccHom m) σ).trans
              (FDRep.character_actionRes _ (Equiv.Perm.finCastSuccHom (m + 1)) _)
          rw [hXσ, character_spechtModuleℂ_intCast, spechtChar_finCastSuccHom, Int.cast_sum]
          simp_rw [spechtChar_finCastSuccHom, Int.cast_sum, ← character_spechtModuleℂ_intCast,
            Finset.sum_filter]
          have hinner : ∀ ν : (m + 1).Partition,
              (if YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition lam then
                ∑ mu : m.Partition, if YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition ν
                  then (spechtModuleℂ mu).character σ else 0
              else 0) = ∑ mu : m.Partition,
                if YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition lam ∧
                    YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition ν then
                  (spechtModuleℂ mu).character σ else 0 := fun ν ↦ by
            by_cases hν : YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition lam
            · simp only [hν, ite_true]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
            · simp [hν]
          simp_rw [hinner]; rw [Finset.sum_comm, Finset.sum_apply]
          refine Finset.sum_congr rfl fun mu _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, Pi.smul_apply]
        rw [FDRep.finrank_hom_eq_sum_of_character_eq Triv hchar]
        have hhom_dim : ∀ mu : m.Partition, Module.finrank ℂ (Triv ⟶ spechtModuleℂ mu) =
            if indiscrete m = mu then 1 else 0 := fun mu ↦ by
          by_cases h : indiscrete m = mu <;>
            simp [Triv, FDRep.finrank_hom_simple_simple, spechtModuleℂ_iso_iff, h]
        simp_rw [hhom_dim]
        rw [Finset.sum_eq_single (indiscrete m), ite_true_eq rfl, mul_one]
        · rw [Fintype.card_congr (twoLastTrivialEquivIntermediate lam), Fintype.card_subtype]
          congr 1; ext ν; simp [and_comm]
        · intro nu _ hne; rw [ite_false_eq hne.symm, mul_zero]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      have hrange_eq : LinearMap.range P = W :=
        Submodule.eq_of_le_of_finrank_eq hrange_le (hfin_range.trans hfin_W.symm)
      have hmemW : b T ∈ W := Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩
      rw [← hrange_eq] at hmemW
      rcases LinearMap.mem_range.mp hmemW with ⟨z, hz⟩
      rw [← hz, ← LinearMap.comp_apply, Representation.subgroupTrivialProjector_comp_self]
    · rw [ite_false_eq hT]
      exact subgroupTrivialProjector_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial hn lam T hT

/-- Matrix entries of `Representation.subgroupTrivialProjector lam.spechtUnitaryRep
(Equiv.Perm.finTwoLastStabilizer n)` in the Young orthogonal basis equal `1` on diagonal active
tableaux (`T₁ = T₂ ∧ T₂.IsTwoLastTrivial`) and `0` everywhere else. -/
theorem toMatrix_subgroupTrivialProjector_spechtUnitaryRep {n : ℕ} (lam : n.Partition)
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (Representation.subgroupTrivialProjector lam.spechtUnitaryRep
        (Equiv.Perm.finTwoLastStabilizer n)) T₁ T₂ =
      if T₁ = T₂ ∧ T₂.IsTwoLastTrivial then 1 else 0 := by
  classical
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  rw [LinearMap.toMatrix_apply, bℂ.coe_toBasis, bℂ.coe_toBasis_repr_apply,
    subgroupTrivialProjector_spechtUnitaryRep_basisFun]
  by_cases hT₂ : T₂.IsTwoLastTrivial
  · rw [ite_true_eq hT₂, bℂ.repr_apply_apply, (orthonormal_iff_ite.mp bℂ.orthonormal) T₁ T₂]
    by_cases h12 : T₁ = T₂
    · rw [ite_true_eq h12, ite_true_eq ⟨h12, hT₂⟩]
    · rw [ite_false_eq h12, ite_false_eq fun h : T₁ = T₂ ∧ T₂.IsTwoLastTrivial ↦ h12 h.1]
  · rw [ite_false_eq hT₂, map_zero, PiLp.zero_apply,
      ite_false_eq fun h : T₁ = T₂ ∧ T₂.IsTwoLastTrivial ↦ hT₂ h.2]

/-- **Diagonal subgroup projector theorem (complex sum form)**: the subgroup average of
`lam.spechtUnitaryRep` over `Equiv.Perm.finTwoLastStabilizer n` acts diagonally on
`EuclideanSpace.basisFun _ ℂ T`, fixing `e_T` if `T.IsTwoLastTrivial` and sending `e_T` to `0`
otherwise. -/
theorem twoLastAvg_spechtUnitaryRep_basisFun {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    ((Fintype.card (Equiv.Perm.finTwoLastStabilizer n) : ℂ)⁻¹ •
      ∑ h : Equiv.Perm.finTwoLastStabilizer n, lam.spechtUnitaryRep h.val)
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T) =
    if T.IsTwoLastTrivial then
      EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T
    else 0 := by
  have h := subgroupTrivialProjector_spechtUnitaryRep_basisFun lam T
  rwa [Representation.subgroupTrivialProjector_apply, ← LinearMap.sum_apply,
    ← LinearMap.smul_apply] at h

/-- **Diagonal subgroup projector theorem (real orthogonal form)**: the subgroup average of
`TauCeti.spechtOrthogonalRep lam` over `Equiv.Perm.finTwoLastStabilizer n` acts diagonally on
`EuclideanSpace.basisFun _ ℝ T`, fixing `e_T` if `T.IsTwoLastTrivial` and sending `e_T` to `0`
otherwise. -/
theorem twoLastAvg_spechtOrthogonalRep_basisFun {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    ((Fintype.card (Equiv.Perm.finTwoLastStabilizer n) : ℝ)⁻¹ •
      ∑ h : Equiv.Perm.finTwoLastStabilizer n, spechtOrthogonalRep lam h.val)
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T) =
    if T.IsTwoLastTrivial then
      EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T
    else 0 := by
  classical
  let κ := StandardYoungTableau (YoungDiagram.ofPartition lam)
  let bℝ := EuclideanSpace.basisFun κ ℝ; let bℂ := EuclideanSpace.basisFun κ ℂ
  let H := Equiv.Perm.finTwoLastStabilizer n
  refine bℝ.repr.injective (PiLp.ext fun T' ↦ Complex.ofReal_injective ?_)
  rw [bℝ.repr_apply_apply, bℝ.repr_apply_apply]
  have hℂ := congrArg (fun v ↦ ⟪bℂ T', v⟫_ℂ) (twoLastAvg_spechtUnitaryRep_basisFun lam T)
  have hlhs : ((⟪bℝ T', ((Fintype.card H : ℝ)⁻¹ •
      ∑ h : H, spechtOrthogonalRep lam h.val) (bℝ T)⟫_ℝ : ℝ) : ℂ) =
      ⟪bℂ T', ((Fintype.card H : ℂ)⁻¹ • ∑ h : H, lam.spechtUnitaryRep h.val) (bℂ T)⟫_ℂ := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hm := toMatrix_spechtUnitaryRep lam h.val T' T
    rwa [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, bℂ.coe_toBasis, bℝ.coe_toBasis,
      bℂ.coe_toBasis_repr_apply, bℝ.coe_toBasis_repr_apply, bℂ.repr_apply_apply,
      bℝ.repr_apply_apply, eq_comm] at hm
  rw [hlhs, hℂ]
  by_cases hT : T.IsTwoLastTrivial
  · rw [ite_true_eq hT, ite_true_eq hT,
      (orthonormal_iff_ite.mp bℝ.orthonormal) T' T, (orthonormal_iff_ite.mp bℂ.orthonormal) T' T]
    by_cases hTT : T' = T <;> simp [hTT]
  · rw [ite_false_eq hT, ite_false_eq hT]; simp

/-! ### 3. Active Partition Classification, Multiplicities, and Concrete Benchmark -/

/-- The four-element active partition set
$\Lambda_n = \{(n), (n - 1, 1), (n - 2, 2), (n - 2, 1, 1)\}$ for $S_{n-2} \le S_n$. -/
def twoLastActiveSet (n : ℕ) : Finset n.Partition :=
  {indiscrete n, hookPartition n 1, schreyerPartition n 2, hookPartition n 2}

/-- Defining equation for `Nat.Partition.twoLastActiveSet`. -/
theorem twoLastActiveSet_def (n : ℕ) :
    twoLastActiveSet n =
      {indiscrete n, hookPartition n 1, schreyerPartition n 2, hookPartition n 2} := (rfl)

/-- Membership characterization for `Nat.Partition.twoLastActiveSet`. -/
@[simp, grind =]
theorem mem_twoLastActiveSet_iff {n : ℕ} {lam : n.Partition} :
    lam ∈ twoLastActiveSet n ↔
      lam = indiscrete n ∨ lam = hookPartition n 1 ∨
        lam = schreyerPartition n 2 ∨ lam = hookPartition n 2 := by
  simp [twoLastActiveSet_def]

private theorem rowLen_one_indiscrete (n : ℕ) :
    (YoungDiagram.ofPartition (indiscrete n)).rowLen 1 = 0 :=
  YoungDiagram.rowLen_eq_zero_iff.mpr (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)

/-- For `2 ≤ n`, `(n) ≠ (n - 1, 1)`. -/
theorem indiscrete_ne_hookPartition_one {n : ℕ} (hn : 2 ≤ n) :
    indiscrete n ≠ hookPartition n 1 := fun h ↦ by
  have hr := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).rowLen 1) h
  rw [rowLen_one_indiscrete, rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl] at hr
  simp at hr

/-- For `4 ≤ n`, `(n) ≠ (n - 2, 2)`. -/
theorem indiscrete_ne_schreyerPartition_two {n : ℕ} (hn : 4 ≤ n) :
    indiscrete n ≠ schreyerPartition n 2 := fun h ↦ by
  have hr := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).rowLen 1) h
  rw [rowLen_one_indiscrete, rowLen_ofPartition_schreyerPartition_one le_rfl hn] at hr; simp at hr

/-- For `3 ≤ n`, `(n) ≠ (n - 2, 1, 1)`. -/
theorem indiscrete_ne_hookPartition_two {n : ℕ} (hn : 3 ≤ n) :
    indiscrete n ≠ hookPartition n 2 := fun h ↦ by
  have hr := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).rowLen 1) h
  rw [rowLen_one_indiscrete, rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl] at hr
  simp at hr

/-- For `4 ≤ n`, `(n - 1, 1) ≠ (n - 2, 2)`. -/
theorem hookPartition_one_ne_schreyerPartition_two {n : ℕ} (hn : 4 ≤ n) :
    hookPartition n 1 ≠ schreyerPartition n 2 := fun h ↦ by
  have hr := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).rowLen 1) h
  rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl,
    rowLen_ofPartition_schreyerPartition_one le_rfl hn] at hr; simp at hr

/-- For `3 ≤ n`, `(n - 1, 1) ≠ (n - 2, 1, 1)`. -/
theorem hookPartition_one_ne_hookPartition_two {n : ℕ} (hn : 3 ≤ n) :
    hookPartition n 1 ≠ hookPartition n 2 := fun h ↦ by
  have hc := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).colLen 0) h
  rw [colLen_zero_ofPartition_hookPartition (by omega),
    colLen_zero_ofPartition_hookPartition (by omega)] at hc; simp at hc

/-- For `4 ≤ n`, `(n - 2, 2) ≠ (n - 2, 1, 1)`. -/
theorem schreyerPartition_two_ne_hookPartition_two {n : ℕ} (hn : 4 ≤ n) :
    schreyerPartition n 2 ≠ hookPartition n 2 := fun h ↦ by
  have hr := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).rowLen 1) h
  rw [rowLen_ofPartition_schreyerPartition_one le_rfl hn,
    rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl] at hr; simp at hr

private theorem active_insert_notMem {n : ℕ} (hn : 4 ≤ n) :
    indiscrete n ∉ ({hookPartition n 1, schreyerPartition n 2,
      hookPartition n 2} : Finset n.Partition) ∧
    hookPartition n 1 ∉ ({schreyerPartition n 2, hookPartition n 2} : Finset n.Partition) ∧
    schreyerPartition n 2 ∉ ({hookPartition n 2} : Finset n.Partition) :=
  ⟨by simp [indiscrete_ne_hookPartition_one (n := n) (by omega),
      indiscrete_ne_schreyerPartition_two hn,
      indiscrete_ne_hookPartition_two (n := n) (by omega)],
   by simp [hookPartition_one_ne_schreyerPartition_two hn,
      hookPartition_one_ne_hookPartition_two (n := n) (by omega)],
   by simp [schreyerPartition_two_ne_hookPartition_two hn]⟩

/-- For `4 ≤ n`, the active partition set `twoLastActiveSet n` has cardinality `4`. -/
@[simp]
theorem card_twoLastActiveSet {n : ℕ} (hn : 4 ≤ n) :
    (twoLastActiveSet n).card = 4 := by
  obtain ⟨hm1, hm2, hm3⟩ := active_insert_notMem hn
  rw [twoLastActiveSet_def, Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
    Finset.card_insert_of_notMem hm3, Finset.card_singleton]

private theorem twoRow_partition_ext {d : ℕ} {p q : d.Partition}
    (hp : (YoungDiagram.ofPartition p).colLen 0 ≤ 2)
    (hq : (YoungDiagram.ofPartition q).colLen 0 ≤ 2)
    (hr1 : (YoungDiagram.ofPartition p).rowLen 1 = (YoungDiagram.ofPartition q).rowLen 1) :
    p = q := by
  suffices hrow : ∀ r, (YoungDiagram.ofPartition p).rowLen r =
      (YoungDiagram.ofPartition q).rowLen r by
    apply YoungDiagram.ofPartition_injective; ext ⟨r, c⟩
    change (r, c) ∈ YoungDiagram.ofPartition p ↔ (r, c) ∈ YoungDiagram.ofPartition q
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hrow r]
  intro r
  have hs1 := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition p) hp
  have hs2 := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition q) hq
  rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hs1 hs2
  rcases r with _ | _ | r
  · omega
  · exact hr1
  · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hp.trans (by omega)),
      YoungDiagram.rowLen_eq_zero_iff.mpr (hq.trans (by omega))]

private theorem threeRow_partition_ext {d : ℕ} {p q : d.Partition}
    (hp : (YoungDiagram.ofPartition p).colLen 0 ≤ 3)
    (hq : (YoungDiagram.ofPartition q).colLen 0 ≤ 3)
    (hr0 : (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition q).rowLen 0)
    (hr1 : (YoungDiagram.ofPartition p).rowLen 1 = (YoungDiagram.ofPartition q).rowLen 1) :
    p = q := by
  suffices hrow : ∀ r, (YoungDiagram.ofPartition p).rowLen r =
      (YoungDiagram.ofPartition q).rowLen r by
    apply YoungDiagram.ofPartition_injective; ext ⟨r, c⟩
    change (r, c) ∈ YoungDiagram.ofPartition p ↔ (r, c) ∈ YoungDiagram.ofPartition q
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hrow r]
  intro r
  have hs1 := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition p) hp
  have hs2 := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition q) hq
  rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hs1 hs2
  rcases r with _ | _ | _ | r
  · exact hr0
  · exact hr1
  · change (YoungDiagram.ofPartition p).rowLen 2 = (YoungDiagram.ofPartition q).rowLen 2; omega
  · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hp.trans (by omega)),
      YoungDiagram.rowLen_eq_zero_iff.mpr (hq.trans (by omega))]

private theorem colLen_le_of_rowZero_and_card {D : YoungDiagram} {r k : ℕ}
    (hr : r ≤ D.rowLen 0) (hcard : D.card < r + k) : D.colLen 0 ≤ k := by
  by_contra hgt
  have hsub : (Finset.Ico 1 (k + 1)).image (·, 0) ∪ (Finset.range r).image (0, ·) ⊆ D.cells := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Finset.mem_range] at hu
    rcases hu with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hdisj : Disjoint ((Finset.Ico 1 (k + 1)).image (·, 0))
      ((Finset.range r).image (0, ·)) := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_range] at h1 h2
    rcases h1 with ⟨i, hi, rfl⟩; rcases h2 with ⟨j, _, hj⟩
    have := (Prod.mk.inj hj).1; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Nat.card_Ico, Finset.card_range] at hc
  change k + 1 - 1 + r ≤ D.card at hc; omega

private theorem ofPartition_indiscrete_add_two_le_iff (m : ℕ) (ν : (m + 3).Partition) :
    YoungDiagram.ofPartition (indiscrete (m + 2)) ≤ YoungDiagram.ofPartition ν ↔
      ν = indiscrete (m + 3) ∨ ν = hookPartition (m + 3) 1 := by
  constructor
  · intro hle
    let E := YoungDiagram.ofPartition ν
    have hr0 : m + 2 ≤ E.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (hle (mem_ofPartition_indiscrete_iff.mpr ⟨rfl, by omega⟩))
    have hcol : E.colLen 0 ≤ 2 :=
      colLen_le_of_rowZero_and_card hr0 (by rw [YoungDiagram.card_ofPartition]; omega)
    have hs := YoungDiagram.card_eq_sum_range_rowLen E hcol
    rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hs
    rcases (by omega : E.rowLen 1 = 0 ∨ E.rowLen 1 = 1) with h0 | h1
    · exact .inl (twoRow_partition_ext hcol
        ((YoungDiagram.colLen_ofPartition_indiscrete_le_one (m + 3)).trans (by omega))
        (by rw [h0, YoungDiagram.rowLen_eq_zero_iff.mpr
          (YoungDiagram.colLen_ofPartition_indiscrete_le_one (m + 3))]))
    · exact .inr (twoRow_partition_ext hcol
        (by rw [colLen_zero_ofPartition_hookPartition (by omega)])
        (by rw [h1, rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp))
  · rintro (rfl | rfl) u hu
    · rw [mem_ofPartition_indiscrete_iff] at hu ⊢; exact ⟨hu.1, by omega⟩
    · rw [mem_ofPartition_indiscrete_iff] at hu; rcases hu with ⟨hu0, hj⟩
      have hu_eq : (u.1, u.2) = (0, u.2) := Prod.ext hu0 rfl
      change (u.1, u.2) ∈ YoungDiagram.ofPartition (hookPartition (m + 3) 1)
      rw [hu_eq, YoungDiagram.mem_iff_lt_rowLen,
        rowLen_ofPartition_hookPartition_zero (by omega)]; omega

private theorem mem_hookPartition_add_three_one_cases {m r c : ℕ}
    (hu : (r, c) ∈ YoungDiagram.ofPartition (hookPartition (m + 3) 1)) :
    (r = 0 ∧ c < m + 2) ∨ (r = 1 ∧ c = 0) := by
  rw [YoungDiagram.mem_iff_lt_rowLen] at hu
  rcases r with _ | _ | r
  · rw [rowLen_ofPartition_hookPartition_zero (by omega)] at hu; exact .inl ⟨rfl, by omega⟩
  · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl] at hu
    simp at hu; exact .inr ⟨rfl, by omega⟩
  · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) (by omega)] at hu; simp at hu

private theorem ofPartition_hookPartition_add_three_one_le_iff (m : ℕ)
    (lam : (m + 4).Partition) :
    YoungDiagram.ofPartition (hookPartition (m + 3) 1) ≤ YoungDiagram.ofPartition lam ↔
      lam = hookPartition (m + 4) 1 ∨
        lam = schreyerPartition (m + 4) 2 ∨
        lam = hookPartition (m + 4) 2 := by
  constructor
  · intro hle
    let D := YoungDiagram.ofPartition lam
    have h0m : (0, m + 1) ∈ D := hle (YoungDiagram.mem_iff_lt_rowLen.mpr (by
      rw [rowLen_ofPartition_hookPartition_zero (by omega)]; omega))
    have h10 : (1, 0) ∈ D := hle (YoungDiagram.mem_iff_lt_rowLen.mpr (by
      rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp))
    have hr0 : m + 2 ≤ D.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h0m
    have hr1 : 1 ≤ D.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp h10
    have hcol : D.colLen 0 ≤ 3 :=
      colLen_le_of_rowZero_and_card hr0 (by rw [YoungDiagram.card_ofPartition]; omega)
    have hs := YoungDiagram.card_eq_sum_range_rowLen D hcol
    rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hs
    rcases (by omega : D.rowLen 2 = 0 ∨ D.rowLen 2 = 1) with h20 | h21
    · have hcol2 : D.colLen 0 ≤ 2 := by
        by_contra hgt2
        have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
          (by omega : 2 < D.colLen 0))
        omega
      rcases (by omega : D.rowLen 1 = 1 ∨ D.rowLen 1 = 2) with h11 | h12
      · exact .inl (twoRow_partition_ext hcol2
          (by rw [colLen_zero_ofPartition_hookPartition (by omega)])
          (by rw [h11, rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp))
      · exact .inr (.inl (twoRow_partition_ext hcol2
          (by rw [colLen_zero_ofPartition_schreyerPartition le_rfl (by omega)])
          (by rw [h12, rowLen_ofPartition_schreyerPartition_one le_rfl (by omega)])))
    · exact .inr (.inr (threeRow_partition_ext hcol
        (by rw [colLen_zero_ofPartition_hookPartition (by omega)])
        (by rw [show D.rowLen 0 = m + 2 by omega,
              rowLen_ofPartition_hookPartition_zero (by omega)]; omega)
        (by rw [show D.rowLen 1 = 1 by omega,
              rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp)))
  · rintro (rfl | rfl | rfl) ⟨r, c⟩ hu <;>
      rcases mem_hookPartition_add_three_one_cases hu with ⟨rfl, hc⟩ | ⟨rfl, rfl⟩ <;>
      rw [YoungDiagram.mem_iff_lt_rowLen]
    · rw [rowLen_ofPartition_hookPartition_zero (by omega)]; omega
    · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp
    · rw [rowLen_ofPartition_schreyerPartition_zero le_rfl (by omega)]; omega
    · rw [rowLen_ofPartition_schreyerPartition_one le_rfl (by omega)]; omega
    · rw [rowLen_ofPartition_hookPartition_zero (by omega)]; omega
    · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp

private theorem card_twoLastTrivial_eq_ite_add_ite {m : ℕ} (lam : (m + 4).Partition) :
    Fintype.card {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} =
      (if YoungDiagram.ofPartition (indiscrete (m + 3)) ≤
          YoungDiagram.ofPartition lam then 1 else 0) +
      (if YoungDiagram.ofPartition (hookPartition (m + 3) 1) ≤
          YoungDiagram.ofPartition lam then 1 else 0) := by
  classical
  rw [Fintype.card_congr (twoLastTrivialEquivIntermediate lam), Fintype.card_subtype]
  let ν₁ := indiscrete (m + 3); let ν₂ := hookPartition (m + 3) 1
  have hne : ν₁ ≠ ν₂ := indiscrete_ne_hookPartition_one (by omega)
  let S := Finset.univ.filter fun ν : (m + 3).Partition ↦
    YoungDiagram.ofPartition (indiscrete (m + 2)) ≤ YoungDiagram.ofPartition ν ∧
      YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition lam
  have hsub : S ⊆ {ν₁, ν₂} := fun ν hν ↦ by
    rcases (ofPartition_indiscrete_add_two_le_iff m ν).mp (Finset.mem_filter.mp hν).2.1 with
      rfl | rfl
    · exact Finset.mem_insert_self ν₁ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self ν₂)
  have hν₁I : YoungDiagram.ofPartition (indiscrete (m + 2)) ≤ YoungDiagram.ofPartition ν₁ :=
    (ofPartition_indiscrete_add_two_le_iff m ν₁).mpr (.inl rfl)
  have hν₂I : YoungDiagram.ofPartition (indiscrete (m + 2)) ≤ YoungDiagram.ofPartition ν₂ :=
    (ofPartition_indiscrete_add_two_le_iff m ν₂).mpr (.inr rfl)
  have h1 : (if ν₁ ∈ S then 1 else 0) =
      if YoungDiagram.ofPartition ν₁ ≤ YoungDiagram.ofPartition lam then 1 else 0 := by
    simp [S, hν₁I]
  have h2 : (if ν₂ ∈ S then 1 else 0) =
      if YoungDiagram.ofPartition ν₂ ≤ YoungDiagram.ofPartition lam then 1 else 0 := by
    simp [S, hν₂I]
  have hScard : S.card = ∑ ν ∈ ({ν₁, ν₂} : Finset (m + 3).Partition), if ν ∈ S then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_comm, Finset.inter_eq_left.mpr hsub,
      Finset.card_eq_sum_ones]
  change S.card = _; rw [hScard, Finset.sum_pair hne, h1, h2]

/-- For `4 ≤ n`, there exists a two-last trivial standard Young tableau of shape `lam` if and only
if `lam ∈ Nat.Partition.twoLastActiveSet n`. -/
theorem nonempty_twoLastTrivial_iff_mem_twoLastActiveSet {n : ℕ} (hn : 4 ≤ n)
    (lam : n.Partition) :
    Nonempty {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ↔
      lam ∈ twoLastActiveSet n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Fintype.card_pos_iff, card_twoLastTrivial_eq_ite_add_ite lam]
  have h1 := ofPartition_indiscrete_add_two_le_iff (m + 1) lam
  have h2 := ofPartition_hookPartition_add_three_one_le_iff m lam
  rw [mem_twoLastActiveSet_iff]; split_ifs <;> tauto

/-- For `4 ≤ n`, the trivial partition `(n)` has `1` two-last trivial standard Young tableau. -/
theorem card_twoLastTrivial_indiscrete {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card {T : StandardYoungTableau
      (YoungDiagram.ofPartition (indiscrete n)) // T.IsTwoLastTrivial} = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_twoLastTrivial_eq_ite_add_ite]
  simp [ofPartition_indiscrete_add_two_le_iff (m + 1),
    ofPartition_hookPartition_add_three_one_le_iff m,
    indiscrete_ne_hookPartition_one (n := m + 4) (by omega),
    indiscrete_ne_schreyerPartition_two (n := m + 4) (by omega),
    indiscrete_ne_hookPartition_two (n := m + 4) (by omega)]

/-- For `4 ≤ n`, `(n - 1, 1)` has `2` two-last trivial standard Young tableaux. -/
theorem card_twoLastTrivial_hookPartition_one {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card {T : StandardYoungTableau
      (YoungDiagram.ofPartition (hookPartition n 1)) // T.IsTwoLastTrivial} = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_twoLastTrivial_eq_ite_add_ite]
  simp [ofPartition_indiscrete_add_two_le_iff (m + 1),
    ofPartition_hookPartition_add_three_one_le_iff m]

/-- For `4 ≤ n`, `(n - 2, 2)` has `1` two-last trivial standard Young tableau. -/
theorem card_twoLastTrivial_schreyerPartition_two {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card {T : StandardYoungTableau
      (YoungDiagram.ofPartition (schreyerPartition n 2)) // T.IsTwoLastTrivial} = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_twoLastTrivial_eq_ite_add_ite]
  simp [ofPartition_indiscrete_add_two_le_iff (m + 1),
    ofPartition_hookPartition_add_three_one_le_iff m,
    (indiscrete_ne_schreyerPartition_two (n := m + 4) (by omega)).symm,
    (hookPartition_one_ne_schreyerPartition_two (n := m + 4) (by omega)).symm]

/-- For `4 ≤ n`, `(n - 2, 1, 1)` has `1` two-last trivial standard Young tableau. -/
theorem card_twoLastTrivial_hookPartition_two {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card {T : StandardYoungTableau
      (YoungDiagram.ofPartition (hookPartition n 2)) // T.IsTwoLastTrivial} = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_twoLastTrivial_eq_ite_add_ite]
  simp [ofPartition_indiscrete_add_two_le_iff (m + 1),
    ofPartition_hookPartition_add_three_one_le_iff m,
    (indiscrete_ne_hookPartition_two (n := m + 4) (by omega)).symm,
    (hookPartition_one_ne_hookPartition_two (n := m + 4) (by omega)).symm]

/-- For `4 ≤ n` and `lam ∉ Nat.Partition.twoLastActiveSet n`, there are `0` two-last trivial
standard Young tableaux of shape `lam`. -/
theorem card_twoLastTrivial_of_not_mem {n : ℕ} (hn : 4 ≤ n) {lam : n.Partition}
    (hlam : lam ∉ twoLastActiveSet n) :
    Fintype.card {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} =
      0 := by
  have _ : IsEmpty {T : StandardYoungTableau
      (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} :=
    ⟨fun x ↦ hlam ((nonempty_twoLastTrivial_iff_mem_twoLastActiveSet hn lam).mp ⟨x⟩)⟩
  exact Fintype.card_eq_zero

private theorem subgroupTrivialProjector_spechtUnitaryRep_eq_zero_of_not_mem {n : ℕ} (hn : 4 ≤ n)
    {lam : n.Partition} (hlam : lam ∉ twoLastActiveSet n) :
    Representation.subgroupTrivialProjector lam.spechtUnitaryRep
      (Equiv.Perm.finTwoLastStabilizer n) = 0 := by
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  refine bℂ.toBasis.ext fun T ↦ ?_
  have hT : ¬ T.IsTwoLastTrivial := fun h ↦
    hlam ((nonempty_twoLastTrivial_iff_mem_twoLastActiveSet hn lam).mp ⟨⟨T, h⟩⟩)
  rw [bℂ.coe_toBasis, LinearMap.zero_apply,
    subgroupTrivialProjector_spechtUnitaryRep_basisFun, ite_false_eq hT]

private theorem sum_twoLastActive {n : ℕ} (hn : 4 ≤ n) (g : n.Partition → ℕ)
    (hg : ∀ lam ∉ twoLastActiveSet n, g lam = 0) :
    (∑ lam : n.Partition, g lam) =
      g (indiscrete n) + g (hookPartition n 1) +
        g (schreyerPartition n 2) + g (hookPartition n 2) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ twoLastActiveSet n)]
  have hzero : ∑ lam ∈ Finset.univ.filter (· ∉ twoLastActiveSet n), g lam = 0 :=
    Finset.sum_eq_zero fun lam hlam ↦ hg lam (Finset.mem_filter.mp hlam).2
  have hfilt : Finset.univ.filter (· ∈ twoLastActiveSet n) = twoLastActiveSet n := by
    ext lam; simp
  obtain ⟨hm1, hm2, hm3⟩ := active_insert_notMem hn
  rw [hzero, add_zero, hfilt, twoLastActiveSet_def,
    Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton,
    add_assoc, add_assoc]

/-- For `4 ≤ n`, the total number of two-last trivial standard Young tableaux across all
partitions of `n` is `1 + 2 + 1 + 1 = 5`. -/
theorem sum_card_twoLastTrivial {n : ℕ} (hn : 4 ≤ n) :
    (∑ lam : n.Partition, Fintype.card
      {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial}) = 5 := by
  rw [sum_twoLastActive hn _ (fun lam hlam ↦ card_twoLastTrivial_of_not_mem hn hlam),
    card_twoLastTrivial_indiscrete hn, card_twoLastTrivial_hookPartition_one hn,
    card_twoLastTrivial_schreyerPartition_two hn, card_twoLastTrivial_hookPartition_two hn]

/-- For `4 ≤ n`, the sum of squares of active tableau multiplicities across all partitions of `n`
equals $1^2 + 2^2 + 1^2 + 1^2 = 7 = |S_{n-2} \backslash S_n / S_{n-2}|$. -/
theorem sum_sq_card_twoLastTrivial {n : ℕ} (hn : 4 ≤ n) :
    (∑ lam : n.Partition, Fintype.card
      {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ^ 2) =
      7 := by
  rw [sum_twoLastActive hn _
      (fun lam hlam ↦ by rw [card_twoLastTrivial_of_not_mem hn hlam]; norm_num),
    card_twoLastTrivial_indiscrete hn, card_twoLastTrivial_hookPartition_one hn,
    card_twoLastTrivial_schreyerPartition_two hn, card_twoLastTrivial_hookPartition_two hn]
  norm_num

/-- Concrete benchmark on $S_4$ ($n = 4$): `(3, 1) = hookPartition 4 1` has `2` two-last trivial
standard Young tableaux and `(2, 2) = schreyerPartition 4 2` has `1` two-last trivial standard
Young tableau. -/
theorem card_twoLastTrivial_four_benchmark :
    Fintype.card {T : StandardYoungTableau
      (YoungDiagram.ofPartition (hookPartition 4 1)) // T.IsTwoLastTrivial} = 2 ∧
    Fintype.card {T : StandardYoungTableau
      (YoungDiagram.ofPartition (schreyerPartition 4 2)) // T.IsTwoLastTrivial} = 1 :=
  ⟨card_twoLastTrivial_hookPartition_one le_rfl,
   card_twoLastTrivial_schreyerPartition_two le_rfl⟩

/-! ### 4. Active Unitary Dimensions, Frobenius Identity, and Fourier Sparsity -/

/-- The complex dimension of the representation space of `lam.spechtUnitaryRep` equals
`Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam)`. -/
theorem finrank_spechtUnitaryRep_eq_finrank_spechtModule {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) =
      Module.finrank ℚ (spechtModule (R := ℚ) lam) := by
  rw [finrank_euclideanSpace, finrank_spechtModule, standardCount_def]

/-- Complex dimension of `spechtUnitaryRep` for the trivial partition `(n)`: `1`. -/
theorem finrank_spechtUnitaryRep_indiscrete (n : ℕ) :
    Module.finrank ℂ (EuclideanSpace ℂ
      (StandardYoungTableau (YoungDiagram.ofPartition (indiscrete n)))) = 1 := by
  rw [finrank_spechtUnitaryRep_eq_finrank_spechtModule, finrank_spechtModule_indiscrete]

/-- Complex dimension of `spechtUnitaryRep` for `(n - 1, 1)` (`2 ≤ n`): `n - 1`. -/
theorem finrank_spechtUnitaryRep_hookPartition_one {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℂ (EuclideanSpace ℂ
      (StandardYoungTableau (YoungDiagram.ofPartition (hookPartition n 1)))) = n - 1 := by
  rw [finrank_spechtUnitaryRep_eq_finrank_spechtModule,
    finrank_spechtModule_hookPartition (by omega), Nat.choose_one_right]

/-- Complex dimension of `spechtUnitaryRep` for `(n - 2, 2)` (`4 ≤ n`): `n * (n - 3) / 2`. -/
theorem finrank_spechtUnitaryRep_schreyerPartition_two {n : ℕ} (hn : 4 ≤ n) :
    Module.finrank ℂ (EuclideanSpace ℂ
      (StandardYoungTableau (YoungDiagram.ofPartition (schreyerPartition n 2)))) =
      n * (n - 3) / 2 := by
  rw [finrank_spechtUnitaryRep_eq_finrank_spechtModule,
    finrank_spechtModule_schreyerPartition (d := n) (k := 2) le_rfl hn]
  simp [show n - 2 - 1 = n - 3 by omega]

/-- Complex dimension of `spechtUnitaryRep` for `(n - 2, 1, 1)` (`3 ≤ n`):
`(n - 1) * (n - 2) / 2`. -/
theorem finrank_spechtUnitaryRep_hookPartition_two {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℂ (EuclideanSpace ℂ
      (StandardYoungTableau (YoungDiagram.ofPartition (hookPartition n 2)))) =
      (n - 1) * (n - 2) / 2 := by
  rw [finrank_spechtUnitaryRep_eq_finrank_spechtModule,
    finrank_spechtModule_hookPartition (by omega), Nat.choose_two_right,
    show n - 1 - 1 = n - 2 by omega]

/-- **Frobenius dimension identity for $S_{n-2} \le S_n$ ($n \ge 4$)**:
$1 \cdot 1 + (n - 1) \cdot 2 + \frac{n(n - 3)}{2} \cdot 1 + \frac{(n - 1)(n - 2)}{2} \cdot 1
= n(n - 1)$. -/
theorem frobenius_twoLastActive_dim_identity {n : ℕ} (hn : 4 ≤ n) :
    1 * 1 + (n - 1) * 2 + (n * (n - 3) / 2) * 1 + ((n - 1) * (n - 2) / 2) * 1 =
      n * (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change 1 * 1 + (m + 3) * 2 + ((m + 4) * (m + 1) / 2) * 1 + ((m + 3) * (m + 2) / 2) * 1 =
    (m + 4) * (m + 3)
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k + 4) * (k + k + 1) = 2 * ((k + 2) * (2 * k + 1)) by ring,
      show (k + k + 3) * (k + k + 2) = 2 * ((2 * k + 3) * (k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    ring
  · rw [show (2 * k + 1 + 4) * (2 * k + 1 + 1) = 2 * ((2 * k + 5) * (k + 1)) by ring,
      show (2 * k + 1 + 3) * (2 * k + 1 + 2) = 2 * ((k + 2) * (2 * k + 3)) by ring,
      Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    ring

/-- **Representation-theoretic Frobenius identity for $S_{n-2} \le S_n$ ($n \ge 4$)**: the sum of
`finrank (spechtUnitaryRep lam)` weighted by the active tableau multiplicity
`card {T // T.IsTwoLastTrivial}` across all `lam : n.Partition` equals `n * (n - 1)`. -/
theorem sum_finrank_spechtUnitaryRep_mul_card_twoLastTrivial {n : ℕ} (hn : 4 ≤ n) :
    (∑ lam : n.Partition,
      Module.finrank ℂ (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) *
        Fintype.card {T : StandardYoungTableau
          (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial}) =
      n * (n - 1) := by
  rw [sum_twoLastActive hn _
      (fun lam hlam ↦ by rw [card_twoLastTrivial_of_not_mem hn hlam, mul_zero]),
    finrank_spechtUnitaryRep_indiscrete, finrank_spechtUnitaryRep_hookPartition_one (by omega),
    finrank_spechtUnitaryRep_schreyerPartition_two hn,
    finrank_spechtUnitaryRep_hookPartition_two (by omega),
    card_twoLastTrivial_indiscrete hn, card_twoLastTrivial_hookPartition_one hn,
    card_twoLastTrivial_schreyerPartition_two hn, card_twoLastTrivial_hookPartition_two hn]
  exact frobenius_twoLastActive_dim_identity hn

/-- Quotient-cardinality form of the Frobenius dimension identity for $S_{n-2} \le S_n$
($n \ge 4$): the active-multiplicity-weighted sum of unitary Specht dimensions equals
`Fintype.card (Equiv.Perm (Fin n) ⧸ Equiv.Perm.finTwoLastStabilizer n)`. -/
theorem sum_finrank_spechtUnitaryRep_mul_card_twoLastTrivial_eq_card_quotient
    {n : ℕ} (hn : 4 ≤ n) :
    (∑ lam : n.Partition,
      Module.finrank ℂ (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) *
        Fintype.card {T : StandardYoungTableau
          (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial}) =
      Fintype.card (Equiv.Perm (Fin n) ⧸ Equiv.Perm.finTwoLastStabilizer n) := by
  rw [sum_finrank_spechtUnitaryRep_mul_card_twoLastTrivial hn,
    Equiv.Perm.card_quotient_finTwoLastStabilizer n (by omega)]

/-- **Normalized Fourier column-sparsity theorem (basis-vector form)**: if
$f : S_n \to \mathbb{C}$ is right-invariant under `Equiv.Perm.finTwoLastStabilizer n`, then
$\widehat{f}_{\mathrm{norm}}(\rho_\lambda)(e_T) = 0$ whenever `¬ T.IsTwoLastTrivial`. -/
theorem normalizedFourierTransform_spechtUnitaryRep_apply_eq_zero_of_not_isTwoLastTrivial
    {n : ℕ} (lam : n.Partition) (f : Equiv.Perm (Fin n) → ℂ)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (h : Equiv.Perm.finTwoLastStabilizer n), f (σ * h.val) = f σ)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (hT : ¬ T.IsTwoLastTrivial) :
    Representation.normalizedFourierTransform f lam.spechtUnitaryRep
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T) =
      0 := by
  rw [← Representation.normalizedFourierTransform_comp_subgroupTrivialProjector_eq_self
    (Equiv.Perm.finTwoLastStabilizer n) hf lam.spechtUnitaryRep, LinearMap.comp_apply,
    subgroupTrivialProjector_spechtUnitaryRep_basisFun, ite_false_eq hT, map_zero]

/-- **Normalized Fourier column-sparsity theorem (matrix-entry form)**: if
$f : S_n \to \mathbb{C}$ is right-invariant under `Equiv.Perm.finTwoLastStabilizer n`, then column
`T₂` of $\widehat{f}_{\mathrm{norm}}(\rho_\lambda)$ vanishes whenever `¬ T₂.IsTwoLastTrivial`. -/
theorem toMatrix_normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial
    {n : ℕ} (lam : n.Partition) (f : Equiv.Perm (Fin n) → ℂ)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (h : Equiv.Perm.finTwoLastStabilizer n), f (σ * h.val) = f σ)
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)) (hT₂ : ¬ T₂.IsTwoLastTrivial) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (Representation.normalizedFourierTransform f lam.spechtUnitaryRep) T₁ T₂ = 0 := by
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  rw [LinearMap.toMatrix_apply, bℂ.coe_toBasis, bℂ.coe_toBasis_repr_apply,
    normalizedFourierTransform_spechtUnitaryRep_apply_eq_zero_of_not_isTwoLastTrivial
      lam f hf T₂ hT₂]; simp

/-- **Normalized Fourier active-irrep block-sparsity theorem**: for $4 \le n$, if
$f : S_n \to \mathbb{C}$ is right-invariant under `Equiv.Perm.finTwoLastStabilizer n`, then
$\widehat{f}_{\mathrm{norm}}(\rho_\lambda) = 0$ for `lam ∉ Nat.Partition.twoLastActiveSet n`. -/
theorem normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_mem_twoLastActiveSet
    {n : ℕ} (hn : 4 ≤ n) (lam : n.Partition) (hlam : lam ∉ twoLastActiveSet n)
    (f : Equiv.Perm (Fin n) → ℂ)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (h : Equiv.Perm.finTwoLastStabilizer n), f (σ * h.val) = f σ) :
    Representation.normalizedFourierTransform f lam.spechtUnitaryRep = 0 := by
  rw [← Representation.normalizedFourierTransform_comp_subgroupTrivialProjector_eq_self
    (Equiv.Perm.finTwoLastStabilizer n) hf lam.spechtUnitaryRep,
    subgroupTrivialProjector_spechtUnitaryRep_eq_zero_of_not_mem hn hlam, LinearMap.comp_zero]

private theorem fourierTransform_eq_card_smul_normalizedFourierTransform {n : ℕ}
    (lam : n.Partition) (f : Equiv.Perm (Fin n) → ℂ) :
    fourierTransform f lam.spechtUnitaryRep = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) •
      Representation.normalizedFourierTransform f lam.spechtUnitaryRep := by
  have hne : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Representation.normalizedFourierTransform_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- **Unnormalized Fourier column-sparsity theorem (basis-vector form)**: if
$f : S_n \to \mathbb{C}$ is right-invariant under `Equiv.Perm.finTwoLastStabilizer n`, then
$\widehat{f}(\rho_\lambda)(e_T) = 0$ whenever `¬ T.IsTwoLastTrivial`. -/
theorem spechtUnitaryRep_fourier_apply_basisFun_eq_zero_of_not_isTwoLastTrivial
    {n : ℕ} (lam : n.Partition) (f : Equiv.Perm (Fin n) → ℂ)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (h : Equiv.Perm.finTwoLastStabilizer n), f (σ * h.val) = f σ)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (hT : ¬ T.IsTwoLastTrivial) :
    fourierTransform f lam.spechtUnitaryRep
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T) =
      0 := by
  rw [fourierTransform_eq_card_smul_normalizedFourierTransform, LinearMap.smul_apply,
    normalizedFourierTransform_spechtUnitaryRep_apply_eq_zero_of_not_isTwoLastTrivial
      lam f hf T hT, smul_zero]

/-- **Unnormalized Fourier column-sparsity theorem (matrix-entry form)**: if
$f : S_n \to \mathbb{C}$ is right-invariant under `Equiv.Perm.finTwoLastStabilizer n`, then column
`T₂` of $\widehat{f}(\rho_\lambda)$ vanishes whenever `¬ T₂.IsTwoLastTrivial`. -/
theorem toMatrix_fourierTransform_spechtUnitaryRep_eq_zero_of_not_isTwoLastTrivial
    {n : ℕ} (lam : n.Partition) (f : Equiv.Perm (Fin n) → ℂ)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (h : Equiv.Perm.finTwoLastStabilizer n), f (σ * h.val) = f σ)
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)) (hT₂ : ¬ T₂.IsTwoLastTrivial) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (fourierTransform f lam.spechtUnitaryRep) T₁ T₂ = 0 := by
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  rw [LinearMap.toMatrix_apply, bℂ.coe_toBasis, bℂ.coe_toBasis_repr_apply,
    spechtUnitaryRep_fourier_apply_basisFun_eq_zero_of_not_isTwoLastTrivial lam f hf T₂ hT₂]; simp

/-- **Unnormalized Fourier active-irrep block-sparsity theorem**: for $4 \le n$, if
$f : S_n \to \mathbb{C}$ is right-invariant under `Equiv.Perm.finTwoLastStabilizer n`, then
$\widehat{f}(\rho_\lambda) = 0$ for every partition `lam ∉ Nat.Partition.twoLastActiveSet n`. -/
theorem spechtUnitaryRep_fourier_eq_zero_of_not_mem_twoLastActiveSet
    {n : ℕ} (hn : 4 ≤ n) (lam : n.Partition) (hlam : lam ∉ twoLastActiveSet n)
    (f : Equiv.Perm (Fin n) → ℂ)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (h : Equiv.Perm.finTwoLastStabilizer n), f (σ * h.val) = f σ) :
    fourierTransform f lam.spechtUnitaryRep = 0 := by
  rw [fourierTransform_eq_card_smul_normalizedFourierTransform,
    normalizedFourierTransform_spechtUnitaryRep_eq_zero_of_not_mem_twoLastActiveSet hn lam hlam f
      hf, smul_zero]

end Nat.Partition
