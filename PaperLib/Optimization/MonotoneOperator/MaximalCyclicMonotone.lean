module

public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Pairing

import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Rockafellar

/-!
# Maximally Cyclically Monotone Operators and Rockafellar's Potential Theorem

This module develops the Hilbert-space and inner-product-space theory of maximally cyclically
monotone set-valued operators `A : H → Set H`, Rockafellar's chain-potential characterization of
cyclically monotone operators, the equivalence between maximal cyclic monotonicity and convex
subdifferentials of proper lower-semicontinuous convex potentials `ψ ∈ Γ₀(H)`, and uniqueness of
the `Γ₀(H)` potential up to an additive real constant, proved under standard Lean axioms.

## Main declarations

- **Definition and basic calculus**: `MonotoneOperator.IsKCyclicallyMonotone.mono`,
  `MonotoneOperator.IsCyclicallyMonotone.mono`, `MonotoneOperator.IsMaximalCyclicallyMonotone`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_def`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_iff`,
  `MonotoneOperator.IsMaximalCyclicallyMonotone.eq_of_subset`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_iff_forall_insert`,
  `MonotoneOperator.IsMaximalCyclicallyMonotone.graph_nonempty`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_of_isCyclicallyMonotone_of_isMaximalMonotone`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_opInv_iff`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_opSmul_iff`.
- **Rockafellar potential and pairing-cost bridge**:
  `MonotoneOperator.isCyclicallyMonotone_iff_exists_fenchelConjugate_subset`,
  `MonotoneOperator.isCyclicallyMonotone_iff_pairingCost`,
  `MonotoneOperator.IsCyclicallyMonotone.exists_inGamma0_subset_subdifferential`,
  `MonotoneOperator.IsMaximalCyclicallyMonotone.exists_inGamma0_subdifferential_eq`.
- **Hilbert-space characterization**:
  `MonotoneOperator.isMaximalCyclicallyMonotone_subdifferential`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_iff_exists_inGamma0_subdifferential_eq`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_iff_isCyclicallyMonotone_and_isMaximalMonotone`,
  `MonotoneOperator.IsMaximalCyclicallyMonotone.isMaximalMonotone`.
- **Uniqueness of potentials up to an additive real constant**:
  `MonotoneOperator.subdifferential_add_const`,
  `MonotoneOperator.subdifferential_eq_iff_exists_add_const`,
  `VariationalAnalysis.InGamma0.subdifferential_eq_iff_exists_add_const`.
- **Non-vacuity and separation witnesses**:
  `MonotoneOperator.isCyclicallyMonotone_empty`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_ofFun_id`,
  `MonotoneOperator.not_isMaximalCyclicallyMonotone_empty`,
  `MonotoneOperator.not_isMaximalCyclicallyMonotone_ofFun_rot90Fun`,
  `MonotoneOperator.exists_isMaximalMonotone_not_isMaximalCyclicallyMonotone`,
  `MonotoneOperator.exists_nonempty_isCyclicallyMonotone_not_isMaximalCyclicallyMonotone`.

## Source correspondence

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Sections 22.1–22.2 (Definition 22.1, Theorem 22.18,
  Corollary 22.19, and Corollary 22.23).

## References

* Masahiro Yukawa, *Continuous Relaxation of Discontinuous Shrinkage Operator: Proximal
  Inclusion and Conversion*, arXiv:2409.05316 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Definition and Basic Calculus of Maximally Cyclically Monotone Operators -/

section Basic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise graph inclusion preserves $k$-cyclic monotonicity. -/
theorem IsKCyclicallyMonotone.mono {k : ℕ} {A B : H → Set H}
    (hB : IsKCyclicallyMonotone k B) (hsub : ∀ x, A x ⊆ B x) :
    IsKCyclicallyMonotone k A :=
  isKCyclicallyMonotone_iff.mpr fun x u hu ↦
    isKCyclicallyMonotone_iff.mp hB x u fun i ↦ hsub (x i) (hu i)

/-- Pointwise graph inclusion preserves cyclic monotonicity. -/
theorem IsCyclicallyMonotone.mono {A B : H → Set H}
    (hB : IsCyclicallyMonotone B) (hsub : ∀ x, A x ⊆ B x) :
    IsCyclicallyMonotone A :=
  isCyclicallyMonotone_iff.mpr fun k _ ↦ (hB.isKCyclicallyMonotone k).mono hsub

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is **maximally cyclically monotone** if it is
cyclically monotone and its graph admits no proper cyclically monotone extension. -/
def IsMaximalCyclicallyMonotone (A : H → Set H) : Prop :=
  IsCyclicallyMonotone A ∧
    ∀ B : H → Set H, IsCyclicallyMonotone B → graph A ⊆ graph B → graph B ⊆ graph A

theorem isMaximalCyclicallyMonotone_def (A : H → Set H) :
    IsMaximalCyclicallyMonotone A ↔
      IsCyclicallyMonotone A ∧
        ∀ B : H → Set H, IsCyclicallyMonotone B → graph A ⊆ graph B → graph B ⊆ graph A :=
  Iff.rfl

@[grind =] theorem isMaximalCyclicallyMonotone_iff {A : H → Set H} :
    IsMaximalCyclicallyMonotone A ↔
      IsCyclicallyMonotone A ∧
        ∀ B : H → Set H, IsCyclicallyMonotone B → graph A ⊆ graph B → graph B ⊆ graph A :=
  Iff.rfl

/-- Every maximally cyclically monotone operator is cyclically monotone. -/
theorem IsMaximalCyclicallyMonotone.isCyclicallyMonotone {A : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) : IsCyclicallyMonotone A :=
  hA.1

/-- Every maximally cyclically monotone operator is monotone. -/
theorem IsMaximalCyclicallyMonotone.isSetMonotone {A : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) : IsSetMonotone A :=
  hA.isCyclicallyMonotone.isSetMonotone

/-- Every maximally cyclically monotone operator is rectangular ($3^*$-monotone). -/
theorem IsMaximalCyclicallyMonotone.isRectangular {A : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) : IsRectangular A :=
  hA.isCyclicallyMonotone.isRectangular

/-- Graph maximality elimination for `IsMaximalCyclicallyMonotone`. -/
theorem IsMaximalCyclicallyMonotone.graph_subset {A B : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) (hB : IsCyclicallyMonotone B)
    (hsub : graph A ⊆ graph B) : graph B ⊆ graph A :=
  hA.2 B hB hsub

/-- Any cyclically monotone operator containing a maximally cyclically monotone operator pointwise
coincides with it. -/
theorem IsMaximalCyclicallyMonotone.eq_of_subset {A B : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) (hB : IsCyclicallyMonotone B)
    (hsub : ∀ x, A x ⊆ B x) : A = B := by
  have hgra : graph B ⊆ graph A :=
    hA.graph_subset hB fun p hp ↦ mem_graph_iff.mpr (hsub p.1 (mem_graph_iff.mp hp))
  ext x u
  exact ⟨fun hu ↦ hsub x hu,
    fun hu ↦ mem_graph_iff.mp (hgra ((mem_graph_iff (p := (x, u))).mpr hu))⟩

/-- Single-pair extension characterization: $A$ is maximally cyclically monotone if and only if
$A$ is cyclically monotone and adjoining any pair $(x, u)$ to $\mathrm{gra}(A)$ preserves cyclic
monotonicity only when $u \in A(x)$. -/
theorem isMaximalCyclicallyMonotone_iff_forall_insert {A : H → Set H} :
    IsMaximalCyclicallyMonotone A ↔
      IsCyclicallyMonotone A ∧
        ∀ x u : H,
          IsCyclicallyMonotone (fun y ↦ {w | (y, w) ∈ insert (x, u) (graph A)}) → u ∈ A x := by
  refine ⟨fun hA ↦ ⟨hA.isCyclicallyMonotone, fun x u hins ↦ ?_⟩, fun ⟨hA, hins⟩ ↦ ⟨hA, ?_⟩⟩
  · have hsub : graph A ⊆ graph (fun y ↦ {w | (y, w) ∈ insert (x, u) (graph A)}) :=
      fun p hp ↦ Set.mem_insert_of_mem _ hp
    have hmem : (x, u) ∈ graph (fun y ↦ {w | (y, w) ∈ insert (x, u) (graph A)}) :=
      Set.mem_insert (x, u) (graph A)
    exact mem_graph_iff.mp (hA.graph_subset hins hsub hmem)
  · intro B hB hsub ⟨x, u⟩ hxu
    refine mem_graph_iff.mpr (hins x u (hB.mono fun y w hw ↦ ?_))
    rcases Set.mem_insert_iff.mp hw with hpair | hmem
    · cases hpair; exact mem_graph_iff.mp hxu
    · exact mem_graph_iff.mp (hsub hmem)

/-- Every maximally cyclically monotone operator on a real inner product space has nonempty
graph. -/
theorem IsMaximalCyclicallyMonotone.graph_nonempty {A : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) : (graph A).Nonempty := by
  by_contra hempty
  have hsub : graph A ⊆ graph (ofFun (id : H → H)) := by
    rw [Set.not_nonempty_iff_eq_empty.mp hempty]
    exact Set.empty_subset _
  have h0 : ((0 : H), (0 : H)) ∈ graph A :=
    hA.graph_subset isCyclicallyMonotone_ofFun_id hsub (mem_graph_iff.mpr rfl)
  exact hempty ⟨(0, 0), h0⟩

/-- Any operator that is both cyclically monotone and maximally monotone is maximally cyclically
monotone. -/
theorem isMaximalCyclicallyMonotone_of_isCyclicallyMonotone_of_isMaximalMonotone {A : H → Set H}
    (hcyc : IsCyclicallyMonotone A) (hmax : IsMaximalMonotone A) :
    IsMaximalCyclicallyMonotone A :=
  ⟨hcyc, fun _ hB hsub ⟨_, _⟩ hxu ↦
    mem_graph_iff.mpr <| hmax.mem_of_monotone fun y v hyv ↦
      hB.isSetMonotone (mem_graph_iff.mp hxu)
        (mem_graph_iff.mp (hsub ((mem_graph_iff (p := (y, v))).mpr hyv)))⟩

/-- Relational inversion preserves maximal cyclic monotonicity. -/
theorem IsMaximalCyclicallyMonotone.opInv {A : H → Set H} (hA : IsMaximalCyclicallyMonotone A) :
    IsMaximalCyclicallyMonotone (MonotoneOperator.opInv A) := by
  refine ⟨isCyclicallyMonotone_opInv_iff.mpr hA.isCyclicallyMonotone,
    fun B hB hsub ⟨u, x⟩ hux ↦ ?_⟩
  have hB' : IsCyclicallyMonotone (MonotoneOperator.opInv B) :=
    isCyclicallyMonotone_opInv_iff.mpr hB
  have hsub' : graph A ⊆ graph (MonotoneOperator.opInv B) := fun ⟨y, v⟩ hyv ↦ by
    have hvy : (v, y) ∈ graph (MonotoneOperator.opInv A) :=
      mem_graph_iff.mpr (mem_opInv_iff.mpr (mem_graph_iff.mp hyv))
    exact mem_graph_iff.mpr (mem_opInv_iff.mpr (mem_graph_iff.mp (hsub hvy)))
  have hxu : (x, u) ∈ graph A :=
    hA.graph_subset hB' hsub' (mem_graph_iff.mpr (mem_opInv_iff.mpr (mem_graph_iff.mp hux)))
  exact mem_graph_iff.mpr (mem_opInv_iff.mpr (mem_graph_iff.mp hxu))

/-- Maximal cyclic monotonicity is invariant under relational inversion $A \mapsto A^{-1}$. -/
@[simp, grind =] theorem isMaximalCyclicallyMonotone_opInv_iff {A : H → Set H} :
    IsMaximalCyclicallyMonotone (opInv A) ↔ IsMaximalCyclicallyMonotone A :=
  ⟨fun h ↦ opInv_opInv A ▸ h.opInv, fun h ↦ h.opInv⟩

/-- Positive scalar multiplication preserves maximal cyclic monotonicity. -/
theorem IsMaximalCyclicallyMonotone.opSmul {c : ℝ} (hc : 0 < c) {A : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) :
    IsMaximalCyclicallyMonotone (MonotoneOperator.opSmul c A) := by
  refine ⟨(isCyclicallyMonotone_opSmul_iff hc).mpr hA.isCyclicallyMonotone,
    fun B hB hsub ⟨x, v⟩ hxv ↦ ?_⟩
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hB' : IsCyclicallyMonotone (MonotoneOperator.opSmul c⁻¹ B) :=
    (isCyclicallyMonotone_opSmul_iff hci).mpr hB
  have hsub' : graph A ⊆ graph (MonotoneOperator.opSmul c⁻¹ B) := fun ⟨y, u⟩ hyu ↦ by
    have hcu : (y, c • u) ∈ graph B :=
      hsub (mem_graph_iff.mpr (mem_opSmul_iff.mpr ⟨u, mem_graph_iff.mp hyu, rfl⟩))
    exact mem_graph_iff.mpr
      (mem_opSmul_iff.mpr ⟨c • u, mem_graph_iff.mp hcu, inv_smul_smul₀ hc.ne' u⟩)
  have hcinv : (x, c⁻¹ • v) ∈ graph A :=
    hA.graph_subset hB' hsub'
      (mem_graph_iff.mpr (mem_opSmul_iff.mpr ⟨v, mem_graph_iff.mp hxv, rfl⟩))
  exact mem_graph_iff.mpr
    (mem_opSmul_iff.mpr ⟨c⁻¹ • v, mem_graph_iff.mp hcinv, smul_inv_smul₀ hc.ne' v⟩)

/-- Maximal cyclic monotonicity is invariant under positive scalar multiplication ($c > 0$). -/
theorem isMaximalCyclicallyMonotone_opSmul_iff {c : ℝ} (hc : 0 < c) {A : H → Set H} :
    IsMaximalCyclicallyMonotone (opSmul c A) ↔ IsMaximalCyclicallyMonotone A :=
  ⟨fun h ↦ by
      simpa only [opSmul_smul, inv_mul_cancel₀ hc.ne', opSmul_one] using
        h.opSmul (inv_pos.mpr hc),
    fun h ↦ h.opSmul hc⟩

end Basic

/-! ### Rockafellar's Chain Potential and Pairing-Cost Bridge -/

section RockafellarPotential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def rockafellarOpChainVal {n : ℕ} (w : Fin (n + 1) → H × H) (x : H) : ℝ :=
  (∑ i : Fin n, ⟪(w i.succ).1 - (w i.castSucc).1, (w i.castSucc).2⟫_ℝ) +
    ⟪x - (w (Fin.last n)).1, (w (Fin.last n)).2⟫_ℝ

private lemma rockafellarOpChainVal_const (p : H × H) (x : H) :
    rockafellarOpChainVal (fun _ : Fin 1 ↦ p) x = ⟪x - p.1, p.2⟫_ℝ := by
  simp [rockafellarOpChainVal]

private lemma rockafellarOpChainVal_snoc {n : ℕ} (w : Fin (n + 1) → H × H) (q : H × H) (x : H) :
    rockafellarOpChainVal (Fin.snoc w q) x = rockafellarOpChainVal w q.1 + ⟪x - q.1, q.2⟫_ℝ := by
  set v : Fin (n + 2) → H × H := Fin.snoc w q with hv
  dsimp only [rockafellarOpChainVal]
  rw [Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin n,
      ⟪(v i.castSucc.succ).1 - (v i.castSucc.castSucc).1, (v i.castSucc.castSucc).2⟫_ℝ =
      ∑ i : Fin n, ⟪(w i.succ).1 - (w i.castSucc).1, (w i.castSucc).2⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [hv, Fin.succ_castSucc, Fin.snoc_castSucc]
  have hlast1 : v (Fin.last n).succ = q := by simp [hv]
  have hlast2 : v (Fin.last n).castSucc = w (Fin.last n) := by simp [hv]
  have hlast3 : v (Fin.last (n + 1)) = q := by simp [hv]
  rw [hsum, hlast1, hlast2, hlast3, add_assoc]

private lemma rockafellarOpChainVal_le_zero {A : H → Set H} (hA : IsCyclicallyMonotone A)
    {n : ℕ} {w : Fin (n + 1) → H × H} (hw : ∀ i, (w i).2 ∈ A (w i).1) :
    rockafellarOpChainVal w (w 0).1 ≤ 0 := by
  have hcyc := isKCyclicallyMonotone_iff.mp (hA.isKCyclicallyMonotone (n + 1))
    (fun i ↦ (w i).1) (fun i ↦ (w i).2) hw
  rw [Fin.sum_univ_castSucc] at hcyc
  have hcast (i : Fin n) : cyclicNext i.castSucc = i.succ := by
    ext
    simp only [cyclicNext_def, Fin.val_castSucc, Fin.val_succ]
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
  have hlast : cyclicNext (Fin.last n) = 0 := by
    ext
    simp only [cyclicNext_def, Fin.val_last, Fin.val_zero, Nat.mod_self]
  have hsum : ∑ i : Fin n,
      ⟪(w i.castSucc).1 - (w (cyclicNext i.castSucc)).1, (w i.castSucc).2⟫_ℝ =
      -∑ i : Fin n, ⟪(w i.succ).1 - (w i.castSucc).1, (w i.castSucc).2⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcast i, ← inner_neg_left, neg_sub]
  have htail :
      ⟪(w (Fin.last n)).1 - (w (cyclicNext (Fin.last n))).1, (w (Fin.last n)).2⟫_ℝ =
        -⟪(w 0).1 - (w (Fin.last n)).1, (w (Fin.last n)).2⟫_ℝ := by
    rw [hlast, ← inner_neg_left, neg_sub]
  rw [hsum, htail] at hcyc
  dsimp only [rockafellarOpChainVal]
  linarith

/-- **Rockafellar's subdifferential inclusion theorem**: a set-valued operator $A : H \to
\mathcal{P}(H)$ on a real inner product space is cyclically monotone if and only if its graph is
contained in the convex subdifferential of a Legendre–Fenchel conjugate $g^*$. -/
theorem isCyclicallyMonotone_iff_exists_fenchelConjugate_subset {A : H → Set H} :
    IsCyclicallyMonotone A ↔
      ∃ g : H → EReal, ∀ ⦃x u : H⦄, u ∈ A x →
        u ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) x := by
  refine ⟨fun hA ↦ ?_, fun ⟨g, hg⟩ ↦
    (isCyclicallyMonotone_subdifferential (TauCeti.fenchelConjugate (innerₗ H) g)).mono
      fun _ _ hu ↦ hg hu⟩
  by_cases hne : (graph A).Nonempty
  · obtain ⟨⟨x₀, u₀⟩, h₀⟩ := hne
    have hu₀ : u₀ ∈ A x₀ := mem_graph_iff.mp h₀
    let φ : H → EReal := fun x ↦
      ⨆ (n : ℕ) (w : Fin (n + 1) → H × H) (_ : w 0 = (x₀, u₀)) (_ : ∀ i, (w i).2 ∈ A (w i).1),
        (rockafellarOpChainVal w x : EReal)
    have hle_φ {n : ℕ} {w : Fin (n + 1) → H × H} (hw0 : w 0 = (x₀, u₀))
        (hw : ∀ i, (w i).2 ∈ A (w i).1) (x : H) :
        (rockafellarOpChainVal w x : EReal) ≤ φ x :=
      le_iSup_of_le n <| le_iSup_of_le w <| le_iSup_of_le hw0 <| le_iSup_of_le hw le_rfl
    have hconst_le (x : H) : ((⟪x - x₀, u₀⟫_ℝ : ℝ) : EReal) ≤ φ x := by
      simpa only [rockafellarOpChainVal_const] using
        (hle_φ (n := 0) (w := fun _ : Fin 1 ↦ (x₀, u₀)) rfl (fun _ ↦ hu₀) x)
    have hne_bot (x : H) : φ x ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hconst_le x)
    have hφ_zero : φ x₀ = 0 := by
      have h0_le : (0 : EReal) ≤ φ x₀ := by
        simpa only [sub_self, inner_zero_left, EReal.coe_zero] using (hconst_le x₀)
      refine le_antisymm ?_ h0_le
      refine iSup_le fun n ↦ iSup_le fun w ↦ iSup_le fun hw0 ↦ iSup_le fun hw ↦ ?_
      have hz := rockafellarOpChainVal_le_zero hA hw
      rw [hw0] at hz
      exact EReal.coe_le_coe_iff.mpr hz
    have hstep {y v : H} (hv : v ∈ A y) (x : H) :
        φ y + (⟪x - y, v⟫_ℝ : EReal) ≤ φ x := by
      cases hx : φ x using EReal.rec with
      | bot => exact absurd hx (hne_bot x)
      | top => exact le_top
      | coe c =>
        have hφy_le : φ y ≤ ((c - ⟪x - y, v⟫_ℝ : ℝ) : EReal) := by
          refine iSup_le fun n ↦ iSup_le fun w ↦ iSup_le fun hw0 ↦ iSup_le fun hw ↦ ?_
          have hsnoc0 : (Fin.snoc w (y, v) : Fin (n + 2) → H × H) 0 = (x₀, u₀) := by
            rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact hw0
          have hsnoc_mem : ∀ i,
              ((Fin.snoc w (y, v) : Fin (n + 2) → H × H) i).2 ∈
                A ((Fin.snoc w (y, v) : Fin (n + 2) → H × H) i).1 := by
            refine Fin.lastCases ?_ fun i ↦ ?_
            · simpa only [Fin.snoc_last] using hv
            · simpa only [Fin.snoc_castSucc] using hw i
          have hbound := hle_φ hsnoc0 hsnoc_mem x
          rw [rockafellarOpChainVal_snoc, hx, EReal.coe_le_coe_iff] at hbound
          exact EReal.coe_le_coe_iff.mpr (by linarith)
        cases hy : φ y using EReal.rec with
        | bot => exact absurd hy (hne_bot y)
        | top =>
          rw [hy] at hφy_le
          exact absurd (top_le_iff.mp hφy_le) (EReal.coe_ne_top _)
        | coe b =>
          rw [hy, EReal.coe_le_coe_iff] at hφy_le
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
    have hmem_φ {y v : H} (hv : v ∈ A y) : v ∈ TauCeti.subdifferential (innerₗ H) φ y := by
      have hne_top : φ y ≠ ⊤ := by
        intro htop
        have h0 := hstep hv x₀
        rw [htop, hφ_zero, EReal.top_add_coe] at h0
        exact EReal.zero_ne_top (top_le_iff.mp h0)
      exact (TauCeti.mem_subdifferential_iff (innerₗ H)).mpr ⟨hne_bot y, hne_top, fun x ↦ by
        simpa only [innerₗ_apply_apply] using hstep hv x⟩
    refine ⟨TauCeti.fenchelConjugate (innerₗ H) φ, fun y v hv ↦ ?_⟩
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_flip_of_le (B := innerₗ H)
        le_rfl le_rfl (hmem_φ hv)
  · refine ⟨⊤, fun x u hu ↦ ?_⟩
    exact absurd ⟨(x, u), (mem_graph_iff (p := (x, u))).mpr hu⟩ hne

/-- Equivalence between operator cyclic monotonicity `MonotoneOperator.IsCyclicallyMonotone A` and
optimal-transport pairing-cost cyclic monotonicity on $\mathrm{gra}(A)$. -/
theorem isCyclicallyMonotone_iff_pairingCost {A : H → Set H} :
    IsCyclicallyMonotone A ↔
      TauCeti.IsCyclicallyMonotone (TauCeti.pairingCost (innerₗ H)) (graph A) := by
  rw [isCyclicallyMonotone_iff_exists_fenchelConjugate_subset,
    TauCeti.isCyclicallyMonotone_pairingCost_iff_exists_fenchelConjugate]
  simp only [flip_innerₗ, Set.subset_def, Prod.forall, mem_graph_iff, Set.mem_ofPred_eq]

/-- Any cyclically monotone operator with nonempty graph is contained in the convex
subdifferential of a proper lower-semicontinuous convex potential $\psi \in \Gamma_0(H)$. -/
theorem IsCyclicallyMonotone.exists_inGamma0_subset_subdifferential {A : H → Set H}
    (hA : IsCyclicallyMonotone A) (hne : (graph A).Nonempty) :
    ∃ ψ : H → EReal, VariationalAnalysis.InGamma0 ψ ∧
      ∀ ⦃x u : H⦄, u ∈ A x → u ∈ TauCeti.subdifferential (innerₗ H) ψ x := by
  obtain ⟨⟨x₀, u₀⟩, h₀⟩ := hne
  obtain ⟨g, hg⟩ := isCyclicallyMonotone_iff_exists_fenchelConjugate_subset.mp hA
  let ψ : H → EReal := TauCeti.fenchelConjugate (innerₗ H) g
  have hu₀ : u₀ ∈ TauCeti.subdifferential (innerₗ H) ψ x₀ := hg (mem_graph_iff.mp h₀)
  have hprop : VariationalAnalysis.IsProperPotential ψ :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hu₀,
        ⟨x₀, TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu₀⟩⟩
  have hγ : VariationalAnalysis.InGamma0 ψ :=
    VariationalAnalysis.inGamma0_iff.mpr
      ⟨hprop, TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g,
        TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g⟩
  exact ⟨ψ, hγ, hg⟩

/-- Every maximally cyclically monotone operator on a real inner product space is the convex
subdifferential $\partial \psi$ of a potential $\psi \in \Gamma_0(H)$. -/
theorem IsMaximalCyclicallyMonotone.exists_inGamma0_subdifferential_eq {A : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) :
    ∃ ψ : H → EReal, VariationalAnalysis.InGamma0 ψ ∧
      A = TauCeti.subdifferential (innerₗ H) ψ := by
  obtain ⟨ψ, hψ, hsub⟩ :=
    hA.isCyclicallyMonotone.exists_inGamma0_subset_subdifferential hA.graph_nonempty
  exact ⟨ψ, hψ, hA.eq_of_subset (isCyclicallyMonotone_subdifferential ψ) fun _ _ hu ↦ hsub hu⟩

end RockafellarPotential

/-! ### Rockafellar's Characterization on Real Hilbert Spaces -/

section HilbertCharacterization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, the convex subdifferential $\partial \psi$ of every potential
$\psi \in \Gamma_0(H)$ is maximally cyclically monotone. -/
theorem isMaximalCyclicallyMonotone_subdifferential {ψ : H → EReal}
    (hψ : VariationalAnalysis.InGamma0 ψ) :
    IsMaximalCyclicallyMonotone (TauCeti.subdifferential (innerₗ H) ψ) :=
  isMaximalCyclicallyMonotone_of_isCyclicallyMonotone_of_isMaximalMonotone
    (isCyclicallyMonotone_subdifferential ψ)
    (isMaximalMonotone_subdifferential hψ.isProperPotential hψ.convex_epigraph
      hψ.lowerSemicontinuous)

/-- **Rockafellar's theorem on Hilbert spaces**: a set-valued operator $A : H \to \mathcal{P}(H)$
is maximally cyclically monotone if and only if $A = \partial \psi$ for some $\psi \in
\Gamma_0(H)$. -/
theorem isMaximalCyclicallyMonotone_iff_exists_inGamma0_subdifferential_eq {A : H → Set H} :
    IsMaximalCyclicallyMonotone A ↔
      ∃ ψ : H → EReal, VariationalAnalysis.InGamma0 ψ ∧
        A = TauCeti.subdifferential (innerₗ H) ψ :=
  ⟨fun hA ↦ hA.exists_inGamma0_subdifferential_eq,
    fun ⟨_, hψ, hEq⟩ ↦ hEq ▸ isMaximalCyclicallyMonotone_subdifferential hψ⟩

/-- On a real Hilbert space, every maximally cyclically monotone operator is maximally
monotone. -/
theorem IsMaximalCyclicallyMonotone.isMaximalMonotone {A : H → Set H}
    (hA : IsMaximalCyclicallyMonotone A) : IsMaximalMonotone A := by
  obtain ⟨ψ, hψ, rfl⟩ := hA.exists_inGamma0_subdifferential_eq
  exact isMaximalMonotone_subdifferential hψ.isProperPotential hψ.convex_epigraph
    hψ.lowerSemicontinuous

/-- On a real Hilbert space, $A$ is maximally cyclically monotone if and only if $A$ is both
cyclically monotone and maximally monotone. -/
theorem isMaximalCyclicallyMonotone_iff_isCyclicallyMonotone_and_isMaximalMonotone
    {A : H → Set H} :
    IsMaximalCyclicallyMonotone A ↔ IsCyclicallyMonotone A ∧ IsMaximalMonotone A :=
  ⟨fun hA ↦ ⟨hA.isCyclicallyMonotone, hA.isMaximalMonotone⟩,
    fun ⟨hcyc, hmax⟩ ↦
      isMaximalCyclicallyMonotone_of_isCyclicallyMonotone_of_isMaximalMonotone hcyc hmax⟩

end HilbertCharacterization

/-! ### Uniqueness of $\Gamma_0(H)$ Potentials Up to an Additive Real Constant -/

section PotentialUniqueness

/-- Adding a finite real constant to an extended-real potential leaves its convex subdifferential
unchanged. -/
theorem subdifferential_add_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → EReal) (c : ℝ) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ ψ x + (c : EReal)) =
      TauCeti.subdifferential (innerₗ H) ψ := by
  ext x u
  simpa only [map_zero, zero_add, sub_zero] using
    TauCeti.mem_subdifferential_add_affine_iff (B := innerₗ H) (f := ψ) (x := x) (y := u) 0 c

private lemma fenchelConjugate_add_halfNormSq_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ψ : H → EReal}
    (hψ : VariationalAnalysis.InGamma0 ψ) (x : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ ψ y + VariationalAnalysis.halfNormSq y) x =
      (((2 : ℝ)⁻¹ * ‖x‖ ^ 2 - (TauCeti.moreauYosida ψ 1 x).toReal : ℝ) : EReal) := by
  have hconj := VariationalAnalysis.fenchelConjugate_add_inv_mul_halfNormSq ψ zero_lt_one x
  have hmy_top := VariationalAnalysis.moreauYosida_ne_top hψ.isProperPotential zero_lt_one x
  have hmy_bot := VariationalAnalysis.moreauYosida_ne_bot hψ.isProperPotential hψ.convex_epigraph
    hψ.lowerSemicontinuous zero_lt_one x
  have hτ : (⟨1, zero_lt_one.le⟩ : ℝ≥0) = (1 : ℝ≥0) := by ext; rfl
  have hmy_eq : TauCeti.moreauYosida ψ 1 x = ((TauCeti.moreauYosida ψ 1 x).toReal : EReal) :=
    (EReal.coe_toReal hmy_top hmy_bot).symm
  rw [hτ] at hconj
  simp only [inv_one, EReal.coe_one, one_mul, one_smul] at hconj
  conv_lhs => rw [hconj, VariationalAnalysis.halfNormSq_apply, hmy_eq, ← EReal.coe_sub]

private lemma ereal_eq_add_coe_of_add_coe_eq {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    {r c : ℝ} (h : a + (r : EReal) = b + (r : EReal) + (c : EReal)) :
    a = b + (c : EReal) := by
  cases a using EReal.rec with
  | bot => exact absurd rfl ha
  | top =>
    cases b using EReal.rec with
    | bot => exact absurd rfl hb
    | top => rw [EReal.top_add_coe]
    | coe y =>
      rw [EReal.top_add_coe, ← EReal.coe_add, ← EReal.coe_add] at h
      exact absurd h (EReal.top_ne_coe _)
  | coe x =>
    cases b using EReal.rec with
    | bot => exact absurd rfl hb
    | top =>
      rw [← EReal.coe_add, EReal.top_add_coe, EReal.top_add_coe] at h
      exact absurd h.symm (EReal.top_ne_coe _)
    | coe y =>
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith

section HilbertUniqueness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Uniqueness of $\Gamma_0(H)$ potentials up to an additive real constant**: for
$\psi_1, \psi_2 \in \Gamma_0(H)$ on a real Hilbert space, $\partial \psi_1 = \partial \psi_2$ if
and only if $\psi_1 = \psi_2 + c$ for some real constant $c \in \mathbb{R}$. -/
theorem subdifferential_eq_iff_exists_add_const {ψ₁ ψ₂ : H → EReal}
    (h₁ : VariationalAnalysis.InGamma0 ψ₁) (h₂ : VariationalAnalysis.InGamma0 ψ₂) :
    TauCeti.subdifferential (innerₗ H) ψ₁ = TauCeti.subdifferential (innerₗ H) ψ₂ ↔
      ∃ c : ℝ, ψ₁ = fun x ↦ ψ₂ x + (c : EReal) := by
  refine ⟨fun hsub ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ subdifferential_add_const ψ₂ c⟩
  have hprox (x : H) : VariationalAnalysis.proximalOp ψ₁ 1 x =
      VariationalAnalysis.proximalOp ψ₂ 1 x := by
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential h₂.isProperPotential
      h₂.convex_epigraph h₂.lowerSemicontinuous zero_lt_one, ← hsub]
    exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential h₁.isProperPotential
      h₁.convex_epigraph h₁.lowerSemicontinuous zero_lt_one x
  let e₁ : H → ℝ := fun z ↦ (TauCeti.moreauYosida ψ₁ 1 z).toReal
  let e₂ : H → ℝ := fun z ↦ (TauCeti.moreauYosida ψ₂ 1 z).toReal
  let c : ℝ := e₁ 0 - e₂ 0
  have he_eq (u : H) : e₁ u = e₂ u + c := by
    let γ : ℝ → ℝ := fun t ↦ e₁ (t • u) - e₂ (t • u)
    have hγ_deriv (t : ℝ) : HasDerivAt γ 0 t := by
      set z : H := t • u
      have hg₁ := hasGradientAt_iff_isLittleO.mp
        (VariationalAnalysis.hasGradientAt_toReal_moreauYosida h₁.isProperPotential
          h₁.convex_epigraph h₁.lowerSemicontinuous zero_lt_one z)
      have hg₂ := hasGradientAt_iff_isLittleO.mp
        (VariationalAnalysis.hasGradientAt_toReal_moreauYosida h₂.isProperPotential
          h₂.convex_epigraph h₂.lowerSemicontinuous zero_lt_one z)
      rw [hprox z] at hg₁
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hδ : 0 < ε / (2 * (‖u‖ + 1)) := by positivity
      have hev₁ := Asymptotics.isLittleO_iff.mp hg₁ hδ
      have hev₂ := Asymptotics.isLittleO_iff.mp hg₂ hδ
      have hcont : ContinuousAt (fun s : ℝ ↦ s • u) t :=
        (continuous_id.smul continuous_const).continuousAt
      filter_upwards [hcont.eventually (hev₁.and hev₂)] with s ⟨hs₁, hs₂⟩
      simp only [Real.norm_eq_abs, smul_zero, sub_zero] at hs₁ hs₂ ⊢
      have htri : |γ s - γ t| ≤
          |e₁ (s • u) - e₁ z - ⟪((1 : ℝ≥0) : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp ψ₂ 1 z),
            s • u - z⟫_ℝ| +
          |e₂ (s • u) - e₂ z - ⟪((1 : ℝ≥0) : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp ψ₂ 1 z),
            s • u - z⟫_ℝ| := by
        have hid : γ s - γ t =
            (e₁ (s • u) - e₁ z - ⟪((1 : ℝ≥0) : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp ψ₂ 1 z),
              s • u - z⟫_ℝ) -
            (e₂ (s • u) - e₂ z - ⟪((1 : ℝ≥0) : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp ψ₂ 1 z),
              s • u - z⟫_ℝ) := by
          dsimp only [γ, z]; ring
        rw [hid]
        exact abs_sub _ _
      have hnorm : ‖s • u - z‖ = |s - t| * ‖u‖ := by
        rw [show s • u - z = (s - t) • u by dsimp only [z]; rw [sub_smul], norm_smul,
          Real.norm_eq_abs]
      have hmul_le : ε / (‖u‖ + 1) * ‖u‖ ≤ ε := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg u])
      calc |γ s - γ t|
          ≤ ε / (2 * (‖u‖ + 1)) * ‖s • u - z‖ + ε / (2 * (‖u‖ + 1)) * ‖s • u - z‖ :=
            htri.trans (add_le_add hs₁ hs₂)
        _ = (ε / (‖u‖ + 1) * ‖u‖) * |s - t| := by
            rw [hnorm]; field_simp [show (‖u‖ + 1 : ℝ) ≠ 0 by positivity]; ring
        _ ≤ ε * |s - t| := mul_le_mul_of_nonneg_right hmul_le (abs_nonneg _)
    have hconst : γ 1 = γ 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hγ_deriv t).differentiableAt)
        (fun t ↦ (hγ_deriv t).deriv) 1 0
    simp only [γ, one_smul, zero_smul] at hconst
    dsimp only [c]
    linarith
  let Φ₁ : H → EReal := fun y ↦ ψ₁ y + VariationalAnalysis.halfNormSq y
  let Φ₂ : H → EReal := fun y ↦ ψ₂ y + VariationalAnalysis.halfNormSq y
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ H) Φ₁ =
      fun u ↦ TauCeti.fenchelConjugate (innerₗ H) Φ₂ u + ((-c : ℝ) : EReal) := by
    ext u
    rw [fenchelConjugate_add_halfNormSq_eq h₁ u, fenchelConjugate_add_halfNormSq_eq h₂ u,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    change (2 : ℝ)⁻¹ * ‖u‖ ^ 2 - e₁ u = (2 : ℝ)⁻¹ * ‖u‖ ^ 2 - e₂ u + -c
    linarith [he_eq u]
  refine ⟨c, funext fun x ↦ ?_⟩
  have hbiconj : Φ₁ x = Φ₂ x + (c : EReal) := by
    have hbi₁ := congrFun h₁.add_halfNormSq.biconjugate_eq x
    have hbi₂ := congrFun h₂.add_halfNormSq.biconjugate_eq x
    calc Φ₁ x
        = TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) Φ₁) x :=
          hbi₁.symm
      _ = TauCeti.fenchelConjugate (innerₗ H)
            (fun u ↦ TauCeti.fenchelConjugate (innerₗ H) Φ₂ u + ((-c : ℝ) : EReal)) x := by
          rw [hconj_eq]
      _ = TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) Φ₂) x -
            ((-c : ℝ) : EReal) := TauCeti.fenchelConjugate_add_const (innerₗ H) _ _ x
      _ = Φ₂ x + (c : EReal) := by
          rw [hbi₂, sub_eq_add_neg, ← EReal.coe_neg, neg_neg]
  dsimp only [Φ₁, Φ₂] at hbiconj
  rw [VariationalAnalysis.halfNormSq_apply] at hbiconj
  exact ereal_eq_add_coe_of_add_coe_eq (h₁.ne_bot x) (h₂.ne_bot x) hbiconj

end HilbertUniqueness
end PotentialUniqueness

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The empty operator `fun _ ↦ ∅` is cyclically monotone on any real inner product space. -/
theorem isCyclicallyMonotone_empty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsCyclicallyMonotone (fun _ : H ↦ (∅ : Set H)) :=
  (isCyclicallyMonotone_ofFun_id (H := H)).mono fun _ ↦ Set.empty_subset _

/-- The identity operator `ofFun id` is maximally cyclically monotone on any real inner product
space. -/
theorem isMaximalCyclicallyMonotone_ofFun_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsMaximalCyclicallyMonotone (ofFun (id : H → H)) :=
  isMaximalCyclicallyMonotone_of_isCyclicallyMonotone_of_isMaximalMonotone
    isCyclicallyMonotone_ofFun_id isMaximalMonotone_ofFun_id

/-- The empty operator `fun _ ↦ ∅` is never maximally cyclically monotone. -/
theorem not_isMaximalCyclicallyMonotone_empty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : ¬ IsMaximalCyclicallyMonotone (fun _ : H ↦ (∅ : Set H)) :=
  fun h ↦ by
    obtain ⟨⟨_, _⟩, hmem⟩ := h.graph_nonempty
    exact hmem

/-- On `EuclideanSpace ℝ (Fin 2)`, the counterclockwise $\pi/2$-rotation `ofFun rot90Fun` is
maximally monotone yet NOT maximally cyclically monotone. -/
theorem not_isMaximalCyclicallyMonotone_ofFun_rot90Fun :
    ¬ IsMaximalCyclicallyMonotone (ofFun rot90Fun) :=
  fun h ↦ not_isCyclicallyMonotone_ofFun_rot90Fun h.isCyclicallyMonotone

/-- Separation witness on `EuclideanSpace ℝ (Fin 2)`: there exists an operator that is maximally
monotone yet not maximally cyclically monotone. -/
theorem exists_isMaximalMonotone_not_isMaximalCyclicallyMonotone :
    ∃ A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ ¬ IsMaximalCyclicallyMonotone A :=
  ⟨ofFun rot90Fun, isMaximalMonotone_ofFun_rot90Fun,
    not_isMaximalCyclicallyMonotone_ofFun_rot90Fun⟩

/-- Separation witness on any nontrivial real inner product space: there exists a cyclically
monotone operator with nonempty graph that is not maximally cyclically monotone. -/
theorem exists_nonempty_isCyclicallyMonotone_not_isMaximalCyclicallyMonotone (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, (graph A).Nonempty ∧ IsCyclicallyMonotone A ∧
      ¬ IsMaximalCyclicallyMonotone A := by
  let A : H → Set H := fun x ↦ {u | x = 0 ∧ u = 0}
  have hsub : ∀ x, A x ⊆ ofFun (id : H → H) x := fun x u ⟨hx, hu⟩ ↦ by
    rw [mem_ofFun_iff, id_eq, hx, hu]
  have hcyc : IsCyclicallyMonotone A := isCyclicallyMonotone_ofFun_id.mono hsub
  refine ⟨A, ⟨(0, 0), mem_graph_iff.mpr ⟨rfl, rfl⟩⟩, hcyc, fun hmax ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_mem : (v, v) ∈ graph A :=
    hmax.graph_subset isCyclicallyMonotone_ofFun_id
      (fun p hp ↦ mem_graph_iff.mpr (hsub p.1 (mem_graph_iff.mp hp)))
      (mem_graph_iff.mpr rfl)
  exact hv (mem_graph_iff.mp hv_mem).1

end Witnesses

end MonotoneOperator

namespace VariationalAnalysis

/-- Dot-notation alias of `MonotoneOperator.subdifferential_eq_iff_exists_add_const`: for
$\psi_1, \psi_2 \in \Gamma_0(H)$ on a real Hilbert space, $\partial \psi_1 = \partial \psi_2$ iff
$\psi_1$ and $\psi_2$ differ by an additive real constant. -/
theorem InGamma0.subdifferential_eq_iff_exists_add_const
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ψ₁ ψ₂ : H → EReal} (h₁ : InGamma0 ψ₁) (h₂ : InGamma0 ψ₂) :
    TauCeti.subdifferential (innerₗ H) ψ₁ = TauCeti.subdifferential (innerₗ H) ψ₂ ↔
      ∃ c : ℝ, ψ₁ = fun x ↦ ψ₂ x + (c : EReal) :=
  MonotoneOperator.subdifferential_eq_iff_exists_add_const h₁ h₂

end VariationalAnalysis
