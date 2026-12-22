module

public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic

import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character

/-!
# Multiplicity-Free Pieri and Dual Pieri Rules for Weyl Modules

For $\mathrm{GL}_n(\mathbb{C})$, evaluating characters on the diagonal torus and invoking Weyl's
unitarian trick promotes the symmetric-function Pieri and dual Pieri identities to
representation-level direct-sum decompositions and $\{0, 1\}$-valued intertwining multiplicities:

- `TauCeti.nonempty_equiv_tprod_weylRepOfShape_symPowerRep` and
  `TauCeti.finrank_weylModuleOfShape_mul_finrank_symPower` decompose
  $\mathbb{S}^\nu(\mathbb{C}^n) \otimes_{\mathbb{C}} \mathrm{Sym}^r(\mathbb{C}^n)$ over
  horizontal strips (`(ofPartition lam).InterlacedBy ν`) with $\ell(\lambda) \le n$.
- `TauCeti.nonempty_equiv_tprod_weylRepOfShape_extPowerRep` and
  `TauCeti.finrank_weylModuleOfShape_mul_choose` decompose
  $\mathbb{S}^\nu(\mathbb{C}^n) \otimes_{\mathbb{C}} \bigwedge^r(\mathbb{C}^n)$ over vertical
  strips (`(ofPartition lam).IsVerticalStrip ν`) with $\ell(\lambda) \le n$.
- `TauCeti.finrank_intertwiningMap_weylRepOfShape_tprod_symPowerRep`,
  `TauCeti.finrank_intertwiningMap_weylRepOfShape_tprod_symPowerRep_le_one`,
  `TauCeti.finrank_intertwiningMap_weylRepOfShape_tprod_extPowerRep`, and
  `TauCeti.finrank_intertwiningMap_weylRepOfShape_tprod_extPowerRep_le_one` give exact
  $\{0, 1\}$-valued intertwining multiplicities for $\ell(\lambda) \le n$.

## Main declarations

- `YoungDiagram.instDecidableInterlacedByPieri`,
  `YoungDiagram.instDecidableIsVerticalStripPieri`: decidability instances for horizontal-strip
  interlacing and vertical-strip containment.
- `TauCeti.nonempty_equiv_tprod_weylRepOfShape_symPowerRep`,
  `TauCeti.finrank_weylModuleOfShape_mul_finrank_symPower`,
  `TauCeti.nonempty_equiv_tprod_weylRepOfShape_extPowerRep`,
  `TauCeti.finrank_weylModuleOfShape_mul_choose`,
  `TauCeti.finrank_intertwiningMap_weylRepOfShape_tprod_symPowerRep`,
  `TauCeti.finrank_intertwiningMap_weylRepOfShape_tprod_symPowerRep_le_one`,
  `TauCeti.finrank_intertwiningMap_weylRepOfShape_tprod_extPowerRep`,
  `TauCeti.finrank_intertwiningMap_weylRepOfShape_tprod_extPowerRep_le_one`: representation-level
  Pieri and dual Pieri decompositions, dimension identities, and multiplicity-freeness.

## References

* Kevin D. Stubbs, Michael Ragone, Allan H. MacDonald, Lin Lin, *The Many-Body Ground State
  Manifold of Flat Band Interacting Hamiltonian for Magic Angle Twisted Bilayer Graphene*,
  arXiv:2503.20060 (2025) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Finset Matrix MvPolynomial TensorProduct
open YoungDiagram (ofPartition card_ofPartition)
open scoped DirectSum

/-! ### Decidability of Horizontal-Strip and Vertical-Strip Relations -/

namespace YoungDiagram

/-- Horizontal-strip interlacing `μ.InterlacedBy ν` is decidable by checking rows below
`μ.colLen 0 + ν.colLen 0`, beyond which all row lengths vanish. -/
instance instDecidableInterlacedByPieri (μ ν : YoungDiagram) : Decidable (μ.InterlacedBy ν) :=
  decidable_of_iff
    (∀ i ∈ Finset.range (μ.colLen 0 + ν.colLen 0),
      μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i)
    (by
      rw [interlacedBy_iff]
      refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
      rcases lt_or_ge i (μ.colLen 0 + ν.colLen 0) with hi | hi
      · exact h i (Finset.mem_range.mpr hi)
      · rw [rowLen_eq_zero_iff.mpr (by omega : μ.colLen 0 ≤ i + 1),
          rowLen_eq_zero_iff.mpr (by omega : ν.colLen 0 ≤ i)]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩)

/-- Vertical-strip containment `μ.IsVerticalStrip ν` is decidable by checking rows below
`μ.colLen 0 + ν.colLen 0`, beyond which all row lengths vanish. -/
instance instDecidableIsVerticalStripPieri (μ ν : YoungDiagram) :
    Decidable (μ.IsVerticalStrip ν) :=
  decidable_of_iff
    (∀ i ∈ Finset.range (μ.colLen 0 + ν.colLen 0),
      ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1)
    (by
      rw [isVerticalStrip_iff]
      refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
      rcases lt_or_ge i (μ.colLen 0 + ν.colLen 0) with hi | hi
      · exact h i (Finset.mem_range.mpr hi)
      · rw [rowLen_eq_zero_iff.mpr (by omega : μ.colLen 0 ≤ i),
          rowLen_eq_zero_iff.mpr (by omega : ν.colLen 0 ≤ i)]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩)

end YoungDiagram

namespace TauCeti

/-! ### Multiplicity-Free Pieri and Dual Pieri Rules for Weyl Modules -/

section PieriRules

private theorem sum_filter_eval_diagramSchurPoly_eq_sum_colLen_le {n k : ℕ}
    (P : k.Partition → Prop) [DecidablePred P] {s : Finset k.Partition}
    (hs : ∀ lam, lam ∈ s ↔ P lam) (t : Fin n → ℂ) :
    (∑ lam ∈ s, eval t (diagramSchurPoly n ℂ (ofPartition lam))) =
      ∑ lam : {lam : k.Partition // (ofPartition lam).colLen 0 ≤ n ∧ P lam},
        eval t (diagramSchurPoly n ℂ (ofPartition lam.val)) := by
  have hs_eq : s = Finset.univ.filter P := Finset.ext fun lam ↦ by simp [hs]
  let _ : DecidablePred fun lam : k.Partition ↦
      ¬((ofPartition lam).colLen 0 ≤ n ∧ P lam) := fun _ ↦ inferInstance
  rw [hs_eq, sum_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun lam : k.Partition ↦ (ofPartition lam).colLen 0 ≤ n ∧ P lam)
    (f := fun lam ↦ if P lam then eval t (diagramSchurPoly n ℂ (ofPartition lam)) else 0)]
  have hzero : ∑ x : {lam : k.Partition // ¬((ofPartition lam).colLen 0 ≤ n ∧ P lam)},
      (if P x.val then eval t (diagramSchurPoly n ℂ (ofPartition x.val)) else 0) = 0 := by
    refine Fintype.sum_eq_zero _ fun x ↦ ?_
    by_cases hP : P x.val
    · have hlt : n < (ofPartition x.val).colLen 0 :=
        Nat.lt_of_not_le fun hle ↦ x.property ⟨hle, hP⟩
      rw [ite_eq_left hP, diagramSchurPoly_eq_zero_of_lt_colLen hlt, map_zero]
    · rw [ite_eq_right hP]
  rw [hzero, add_zero]
  exact Fintype.sum_congr _ _ fun x ↦ ite_eq_left x.property.2

private theorem finrank_intertwiningMap_weylRepOfShape_of_equiv_directSum
    {n r : ℕ} {lam ν : YoungDiagram} {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (GL (Fin n) ℂ) W}
    (Q : YoungDiagram → Prop) [DecidablePred Q] (hlam : lam.colLen 0 ≤ n)
    (he : Nonempty (Representation.Equiv
      ((weylRepOfShape ℂ n ν).tprod σ)
      (Representation.directSum fun μ : {μ : (ν.card + r).Partition //
          (ofPartition μ).colLen 0 ≤ n ∧ Q (ofPartition μ)} ↦
        weylRepOfShape ℂ n (ofPartition μ.val)))) :
    Module.finrank ℂ (Representation.IntertwiningMap (weylRepOfShape ℂ n lam)
      ((weylRepOfShape ℂ n ν).tprod σ)) =
      if ν.colLen 0 ≤ n ∧ lam.card = ν.card + r ∧ Q lam then 1 else 0 := by
  classical
  let _ : AddCommGroup (weylModuleOfShape ℂ n lam).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν).toSubmodule := inferInstance
  let _ : AddCommGroup ((weylModuleOfShape ℂ n ν).toSubmodule ⊗[ℂ] W) :=
    Module.addCommMonoidToAddCommGroup ℂ
  by_cases hν : ν.colLen 0 ≤ n
  · let ι := {μ : (ν.card + r).Partition // (ofPartition μ).colLen 0 ≤ n ∧ Q (ofPartition μ)}
    let _ (μ : ι) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition μ.val)).toSubmodule :=
      inferInstance
    let A := Rep.of (X := ↥(weylModuleOfShape ℂ n lam).toSubmodule) (weylRepOfShape ℂ n lam)
    let B (μ : ι) := Rep.of (X := ↥(weylModuleOfShape ℂ n (ofPartition μ.val)).toSubmodule)
      (weylRepOfShape ℂ n (ofPartition μ.val))
    have (μ : ι) : Module.Finite ℂ (A ⟶ B μ) :=
      Module.Finite.equiv (Rep.homLinearEquiv A (B μ)).symm
    obtain ⟨e⟩ := he
    have hdim (μ : ι) :
        Module.finrank ℂ (A ⟶ B μ) = if lam = ofPartition μ.val then 1 else 0 := by
      rw [(Rep.homLinearEquiv A (B μ)).finrank_eq]
      change Module.finrank ℂ
        (Representation.IntertwiningMap (weylRepOfShape ℂ n lam)
          (weylRepOfShape ℂ n (ofPartition μ.val))) = _
      have : (weylRepOfShape ℂ n lam).IsIrreducible :=
        (isIrreducible_weylRepOfShape_iff lam).mpr hlam
      have : (weylRepOfShape ℂ n (ofPartition μ.val)).IsIrreducible :=
        (isIrreducible_weylRepOfShape_iff _).mpr μ.property.1
      by_cases h : lam = ofPartition μ.val
      · rw [ite_eq_left h, h]
        exact Representation.IsIrreducible.finrank_intertwiningMap_self _
      · rw [ite_eq_right h]
        have : IsEmpty ((weylRepOfShape ℂ n lam).Equiv (weylRepOfShape ℂ n (ofPartition μ.val))) :=
          ⟨fun f ↦ h ((nonempty_equiv_weylRepOfShape_iff ℂ hlam).mp ⟨f⟩)⟩
        exact Module.finrank_zero_of_subsingleton
    rw [← (Rep.homLinearEquiv A
      (Rep.of (X := (weylModuleOfShape ℂ n ν).toSubmodule ⊗[ℂ] W)
        ((weylRepOfShape ℂ n ν).tprod σ))).finrank_eq,
      (Linear.homCongr ℂ (Iso.refl A) (Rep.mkIso e)).finrank_eq,
      (Rep.homDirectSumLinearEquiv A B).finrank_eq, Module.finrank_pi_fintype]
    simp_rw [hdim]
    by_cases hcond : lam.card = ν.card + r ∧ Q lam
    · obtain ⟨hcard, hQ⟩ := hcond
      let μ₀ : ι := ⟨lam.toPartition hcard,
        by rwa [YoungDiagram.ofPartition_toPartition],
        by rwa [YoungDiagram.ofPartition_toPartition]⟩
      rw [Fintype.sum_eq_single μ₀ fun μ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext
        (YoungDiagram.ofPartition_injective
          (h.symm.trans (YoungDiagram.ofPartition_toPartition hcard).symm)))]
      rw [ite_eq_left (YoungDiagram.ofPartition_toPartition hcard).symm,
        ite_eq_left (⟨hν, hcard, hQ⟩ : ν.colLen 0 ≤ n ∧ lam.card = ν.card + r ∧ Q lam)]
    · rw [ite_eq_right (fun hc : ν.colLen 0 ≤ n ∧ lam.card = ν.card + r ∧ Q lam ↦ hcond hc.2)]
      refine Fintype.sum_eq_zero _ fun μ ↦ ite_eq_right fun h ↦ hcond ⟨?_, ?_⟩
      · rw [h, card_ofPartition]
      · rw [h]; exact μ.property.2
  · rw [ite_eq_right (fun hc : ν.colLen 0 ≤ n ∧ lam.card = ν.card + r ∧ Q lam ↦ hν hc.1)]
    have hbot : (weylModuleOfShape ℂ n ν).toSubmodule = ⊥ := by
      rw [(weylModuleOfShape_eq_bot_iff ℂ n ν).mpr (Nat.lt_of_not_le hν),
        Subrepresentation.toSubmodule_bot]
    have : Subsingleton (weylModuleOfShape ℂ n ν).toSubmodule := by rw [hbot]; infer_instance
    have : Subsingleton ((weylModuleOfShape ℂ n ν).toSubmodule ⊗[ℂ] W) := inferInstance
    have : Subsingleton (Representation.IntertwiningMap (weylRepOfShape ℂ n lam)
        ((weylRepOfShape ℂ n ν).tprod σ)) :=
      ⟨fun _ _ ↦ Representation.IntertwiningMap.ext (Subsingleton.elim _ _)⟩
    exact Module.finrank_zero_of_subsingleton

/-- **Representation-level symmetric-power Pieri rule for `GL n ℂ`**. For any $n, r \in \mathbb{N}$
and any Young diagram $\nu$, $\mathbb{S}^\nu(\mathbb{C}^n) \otimes_{\mathbb{C}}
\mathrm{Sym}^r(\mathbb{C}^n)$ is equivalent over $\mathrm{GL}_n(\mathbb{C})$ to the direct sum of
$\mathbb{S}^\lambda(\mathbb{C}^n)$ over partitions $\lambda \vdash |\nu| + r$ with at most $n$ rows
such that $\lambda / \nu$ is a horizontal strip. -/
theorem nonempty_equiv_tprod_weylRepOfShape_symPowerRep (n r : ℕ) (ν : YoungDiagram) :
    Nonempty (Representation.Equiv
      ((weylRepOfShape ℂ n ν).tprod (symPowerRep ℂ n r))
      (Representation.directSum fun lam : {lam : (ν.card + r).Partition //
          (ofPartition lam).colLen 0 ≤ n ∧ (ofPartition lam).InterlacedBy ν} ↦
        weylRepOfShape ℂ n (ofPartition lam.val))) := by
  let ι := {lam : (ν.card + r).Partition //
    (ofPartition lam).colLen 0 ≤ n ∧ (ofPartition lam).InterlacedBy ν}
  let _ (lam : ι) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule :=
    inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν).toSubmodule := inferInstance
  let _ : AddCommGroup ((weylModuleOfShape ℂ n ν).toSubmodule ⊗[ℂ] Sym[ℂ]^r (Fin n → ℂ)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    ((isPolynomialRep_weylRepOfShape n ν).isRationalRep.tprod
      (isPolynomialRep_symPowerRep n r).isRationalRep)
    (IsRationalRep.directSum fun lam ↦
      (isPolynomialRep_weylRepOfShape n (ofPartition lam.val)).isRationalRep)
    fun t ↦ ?_
  have hct : ((weylRepOfShape ℂ n ν).tprod (symPowerRep ℂ n r)).character
        (GeneralLinearGroup.diagonal t) =
      (weylRepOfShape ℂ n ν).character (GeneralLinearGroup.diagonal t) *
        (symPowerRep ℂ n r).character (GeneralLinearGroup.diagonal t) :=
    LinearMap.trace_tensorProduct' _ _
  rw [hct, Representation.char_directSum,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
    char_symPowerRep_diagonal, mul_comm, ← eval_mul, hsymm_mul_diagramSchurPoly, map_sum]
  simp only [char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  exact sum_filter_eval_diagramSchurPoly_eq_sum_colLen_le
    (fun lam ↦ (ofPartition lam).InterlacedBy ν) (fun _ ↦ by simp) _

/-- **Dimension identity for the symmetric-power Pieri rule**:
$\dim_{\mathbb{C}} \mathbb{S}^\nu(\mathbb{C}^n) \cdot \dim_{\mathbb{C}}
\mathrm{Sym}^r(\mathbb{C}^n)$ equals the sum of $\dim_{\mathbb{C}} \mathbb{S}^\lambda(\mathbb{C}^n)$
over partitions $\lambda \vdash |\nu| + r$ with $\ell(\lambda) \le n$ and $\lambda / \nu$ a
horizontal strip. -/
theorem finrank_weylModuleOfShape_mul_finrank_symPower (n r : ℕ) (ν : YoungDiagram) :
    Module.finrank ℂ (weylModuleOfShape ℂ n ν).toSubmodule *
        Module.finrank ℂ (Sym[ℂ]^r (Fin n → ℂ)) =
      ∑ lam : {lam : (ν.card + r).Partition //
          (ofPartition lam).colLen 0 ≤ n ∧ (ofPartition lam).InterlacedBy ν},
        Module.finrank ℂ (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule := by
  let ι := {lam : (ν.card + r).Partition //
    (ofPartition lam).colLen 0 ≤ n ∧ (ofPartition lam).InterlacedBy ν}
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν).toSubmodule := inferInstance
  let _ (lam : ι) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule :=
    inferInstance
  obtain ⟨e⟩ := nonempty_equiv_tprod_weylRepOfShape_symPowerRep n r ν
  rw [← Module.finrank_tensorProduct, e.toLinearEquiv.finrank_eq, Module.finrank_directSum]

/-- **Representation-level exterior-power dual Pieri rule for `GL n ℂ`**. For any $n, r \in
\mathbb{N}$ and any Young diagram $\nu$, $\mathbb{S}^\nu(\mathbb{C}^n) \otimes_{\mathbb{C}}
\bigwedge^r(\mathbb{C}^n)$ is equivalent over $\mathrm{GL}_n(\mathbb{C})$ to the direct sum of
$\mathbb{S}^\lambda(\mathbb{C}^n)$ over partitions $\lambda \vdash |\nu| + r$ with at most $n$ rows
such that $\lambda / \nu$ is a vertical strip. -/
theorem nonempty_equiv_tprod_weylRepOfShape_extPowerRep (n r : ℕ) (ν : YoungDiagram) :
    Nonempty (Representation.Equiv
      ((weylRepOfShape ℂ n ν).tprod (extPowerRep ℂ n r))
      (Representation.directSum fun lam : {lam : (ν.card + r).Partition //
          (ofPartition lam).colLen 0 ≤ n ∧ (ofPartition lam).IsVerticalStrip ν} ↦
        weylRepOfShape ℂ n (ofPartition lam.val))) := by
  let ι := {lam : (ν.card + r).Partition //
    (ofPartition lam).colLen 0 ≤ n ∧ (ofPartition lam).IsVerticalStrip ν}
  let _ (lam : ι) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule :=
    inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν).toSubmodule := inferInstance
  let _ : AddCommGroup ((weylModuleOfShape ℂ n ν).toSubmodule ⊗[ℂ] ⋀[ℂ]^r (Fin n → ℂ)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    ((isPolynomialRep_weylRepOfShape n ν).isRationalRep.tprod
      (isPolynomialRep_extPowerRep n r).isRationalRep)
    (IsRationalRep.directSum fun lam ↦
      (isPolynomialRep_weylRepOfShape n (ofPartition lam.val)).isRationalRep)
    fun t ↦ ?_
  have hct : ((weylRepOfShape ℂ n ν).tprod (extPowerRep ℂ n r)).character
        (GeneralLinearGroup.diagonal t) =
      (weylRepOfShape ℂ n ν).character (GeneralLinearGroup.diagonal t) *
        (extPowerRep ℂ n r).character (GeneralLinearGroup.diagonal t) :=
    LinearMap.trace_tensorProduct' _ _
  rw [hct, Representation.char_directSum,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
    char_extPowerRep_diagonal, mul_comm, ← eval_mul, esymm_mul_diagramSchurPoly, map_sum]
  simp only [char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  exact sum_filter_eval_diagramSchurPoly_eq_sum_colLen_le
    (fun lam ↦ (ofPartition lam).IsVerticalStrip ν) (fun _ ↦ by simp) _

/-- **Dimension identity for the exterior-power dual Pieri rule**:
$\dim_{\mathbb{C}} \mathbb{S}^\nu(\mathbb{C}^n) \cdot \binom{n}{r}$ equals the sum of
$\dim_{\mathbb{C}} \mathbb{S}^\lambda(\mathbb{C}^n)$ over partitions $\lambda \vdash |\nu| + r$
with $\ell(\lambda) \le n$ and $\lambda / \nu$ a vertical strip. -/
theorem finrank_weylModuleOfShape_mul_choose (n r : ℕ) (ν : YoungDiagram) :
    Module.finrank ℂ (weylModuleOfShape ℂ n ν).toSubmodule * n.choose r =
      ∑ lam : {lam : (ν.card + r).Partition //
          (ofPartition lam).colLen 0 ≤ n ∧ (ofPartition lam).IsVerticalStrip ν},
        Module.finrank ℂ (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule := by
  let ι := {lam : (ν.card + r).Partition //
    (ofPartition lam).colLen 0 ≤ n ∧ (ofPartition lam).IsVerticalStrip ν}
  let _ : AddCommGroup (weylModuleOfShape ℂ n ν).toSubmodule := inferInstance
  let _ (lam : ι) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule :=
    inferInstance
  obtain ⟨e⟩ := nonempty_equiv_tprod_weylRepOfShape_extPowerRep n r ν
  have hext : Module.finrank ℂ (⋀[ℂ]^r (Fin n → ℂ)) = n.choose r := by
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  rw [← hext, ← Module.finrank_tensorProduct, e.toLinearEquiv.finrank_eq, Module.finrank_directSum]

/-- **Multiplicity formula for the symmetric-power Pieri rule**. For any Young diagram $\lambda$
with at most $n$ rows, the space of $\mathrm{GL}_n(\mathbb{C})$-intertwining maps from
$\mathbb{S}^\lambda(\mathbb{C}^n)$ to $\mathbb{S}^\nu(\mathbb{C}^n) \otimes_{\mathbb{C}}
\mathrm{Sym}^r(\mathbb{C}^n)$ has dimension $1$ if $\ell(\nu) \le n$, $|\lambda| = |\nu| + r$, and
$\lambda / \nu$ is a horizontal strip, and $0$ otherwise. -/
theorem finrank_intertwiningMap_weylRepOfShape_tprod_symPowerRep
    {n : ℕ} {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) (ν : YoungDiagram) (r : ℕ) :
    Module.finrank ℂ (Representation.IntertwiningMap (weylRepOfShape ℂ n lam)
      ((weylRepOfShape ℂ n ν).tprod (symPowerRep ℂ n r))) =
      if ν.colLen 0 ≤ n ∧ lam.card = ν.card + r ∧ lam.InterlacedBy ν then 1 else 0 :=
  finrank_intertwiningMap_weylRepOfShape_of_equiv_directSum (fun μ ↦ μ.InterlacedBy ν) hlam
    (nonempty_equiv_tprod_weylRepOfShape_symPowerRep n r ν)

/-- **Multiplicity-freeness of the symmetric-power Pieri rule**: for $\ell(\lambda) \le n$, the
intertwining space from $\mathbb{S}^\lambda(\mathbb{C}^n)$ into $\mathbb{S}^\nu(\mathbb{C}^n)
\otimes_{\mathbb{C}} \mathrm{Sym}^r(\mathbb{C}^n)$ has dimension at most $1$. -/
theorem finrank_intertwiningMap_weylRepOfShape_tprod_symPowerRep_le_one
    {n : ℕ} {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) (ν : YoungDiagram) (r : ℕ) :
    Module.finrank ℂ (Representation.IntertwiningMap (weylRepOfShape ℂ n lam)
      ((weylRepOfShape ℂ n ν).tprod (symPowerRep ℂ n r))) ≤ 1 := by
  rw [finrank_intertwiningMap_weylRepOfShape_tprod_symPowerRep hlam ν r]
  split_ifs <;> omega

/-- **Multiplicity formula for the exterior-power dual Pieri rule**. For any Young diagram
$\lambda$ with at most $n$ rows, the space of $\mathrm{GL}_n(\mathbb{C})$-intertwining maps from
$\mathbb{S}^\lambda(\mathbb{C}^n)$ to $\mathbb{S}^\nu(\mathbb{C}^n) \otimes_{\mathbb{C}}
\bigwedge^r(\mathbb{C}^n)$ has dimension $1$ if $\ell(\nu) \le n$, $|\lambda| = |\nu| + r$, and
$\lambda / \nu$ is a vertical strip, and $0$ otherwise. -/
theorem finrank_intertwiningMap_weylRepOfShape_tprod_extPowerRep
    {n : ℕ} {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) (ν : YoungDiagram) (r : ℕ) :
    Module.finrank ℂ (Representation.IntertwiningMap (weylRepOfShape ℂ n lam)
      ((weylRepOfShape ℂ n ν).tprod (extPowerRep ℂ n r))) =
      if ν.colLen 0 ≤ n ∧ lam.card = ν.card + r ∧ lam.IsVerticalStrip ν then 1 else 0 :=
  finrank_intertwiningMap_weylRepOfShape_of_equiv_directSum (fun μ ↦ μ.IsVerticalStrip ν) hlam
    (nonempty_equiv_tprod_weylRepOfShape_extPowerRep n r ν)

/-- **Multiplicity-freeness of the exterior-power dual Pieri rule**: for $\ell(\lambda) \le n$, the
intertwining space from $\mathbb{S}^\lambda(\mathbb{C}^n)$ into $\mathbb{S}^\nu(\mathbb{C}^n)
\otimes_{\mathbb{C}} \bigwedge^r(\mathbb{C}^n)$ has dimension at most $1$. -/
theorem finrank_intertwiningMap_weylRepOfShape_tprod_extPowerRep_le_one
    {n : ℕ} {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) (ν : YoungDiagram) (r : ℕ) :
    Module.finrank ℂ (Representation.IntertwiningMap (weylRepOfShape ℂ n lam)
      ((weylRepOfShape ℂ n ν).tprod (extPowerRep ℂ n r))) ≤ 1 := by
  rw [finrank_intertwiningMap_weylRepOfShape_tprod_extPowerRep hlam ν r]
  split_ifs <;> omega

end PieriRules

end TauCeti
