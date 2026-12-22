module

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannScheme
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Point and Hyperplane Indicators and Projective Duality on the Grassmann Scheme

This module develops canonical point and hyperplane indicator vectors on
`GrassmannScheme.Space F V k` and projective duality maps between `GrassmannScheme.Space F V k` and
`GrassmannScheme.Space F (Module.Dual F V) (Module.finrank F V - k)`:

- **Point and hyperplane indicators**: `GrassmannScheme.pointIndicator` and
  `GrassmannScheme.hyperplaneIndicator` on `GrassmannScheme.Space F V k`, explicit line-weight
  preimages (`GrassmannScheme.pointIndicator_eq_inclOpAdj`, `GrassmannScheme.ones_eq_inclOpAdj`,
  `GrassmannScheme.hyperplaneIndicator_eq_inclOpAdj`), membership in the degree-$1$ inclusion
  subspace `inclSubspace k 1` (`GrassmannScheme.pointIndicator_mem_inclSubspace_one`,
  `GrassmannScheme.hyperplaneIndicator_mem_inclSubspace_one`,
  `GrassmannScheme.const_mem_inclSubspace_one`), and closure under Boolean complementation
  $f \mapsto \mathbf{1} - f$ (`GrassmannScheme.one_sub_mem_inclSubspace_one`).
- **Grassmannian duality transport**: `GrassmannScheme.dualAnnihilatorEquiv` and
  `GrassmannScheme.dualSpaceMap` induced by `Submodule.dualAnnihilator`, preserving $\{0, 1\}$-
  valuedness, Boolean complements, and the degree-$1$ inclusion subspace
  (`GrassmannScheme.dualSpaceMap_mem_inclSubspace_one`), while interchanging point and hyperplane
  indicators.

## Main declarations

- `GrassmannScheme.pointIndicator`, `GrassmannScheme.pointIndicator_def`,
  `GrassmannScheme.pointIndicator_apply`, `GrassmannScheme.pointIndicator_apply_of_mem`,
  `GrassmannScheme.pointIndicator_apply_of_notMem`, `GrassmannScheme.pointIndicator_apply_ite`,
  `GrassmannScheme.pointIndicator_zero_or_one`, `GrassmannScheme.pointIndicator_eq_inclOpAdj`,
  `GrassmannScheme.pointIndicator_mem_inclSubspace_one`.
- `GrassmannScheme.hyperplaneIndicator`, `GrassmannScheme.hyperplaneIndicator_def`,
  `GrassmannScheme.hyperplaneIndicator_apply`, `GrassmannScheme.hyperplaneIndicator_apply_of_le`,
  `GrassmannScheme.hyperplaneIndicator_apply_of_not_le`,
  `GrassmannScheme.hyperplaneIndicator_apply_ite`,
  `GrassmannScheme.hyperplaneIndicator_zero_or_one`,
  `GrassmannScheme.hyperplaneIndicator_eq_inclOpAdj`,
  `GrassmannScheme.hyperplaneIndicator_mem_inclSubspace_one`.
- `GrassmannScheme.ones_eq_inclOpAdj`, `GrassmannScheme.const_mem_inclSubspace_one`,
  `GrassmannScheme.one_sub_mem_inclSubspace_one`.
- `GrassmannScheme.dualAnnihilatorEquiv`, `GrassmannScheme.dualAnnihilatorEquiv_submodule`,
  `GrassmannScheme.dualAnnihilatorEquiv_symm_submodule`,
  `GrassmannScheme.dualAnnihilatorEquiv_le_iff`.
- `GrassmannScheme.dualSpaceMap`, `GrassmannScheme.dualSpaceMap_def`,
  `GrassmannScheme.dualSpaceMap_apply`, `GrassmannScheme.dualSpaceMap_symm_apply`,
  `GrassmannScheme.dualSpaceMap_apply_equiv`, `GrassmannScheme.dualSpaceMap_zero_or_one_iff`,
  `GrassmannScheme.dualSpaceMap_one_sub`, `GrassmannScheme.dualSpaceMap_symm_one_sub`,
  `GrassmannScheme.dualSpaceMap_pointIndicator`, `GrassmannScheme.dualSpaceMap_symm_pointIndicator`,
  `GrassmannScheme.dualSpaceMap_hyperplaneIndicator`,
  `GrassmannScheme.dualSpaceMap_symm_hyperplaneIndicator`,
  `GrassmannScheme.dualSpaceMap_point_add_hyperplaneIndicator`,
  `GrassmannScheme.dualSpaceMap_symm_point_add_hyperplaneIndicator`,
  `GrassmannScheme.dualSpaceMap_mem_inclSubspace_one`.

## References

* Yuval Filmus, Anqi Li, Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme*,
  arXiv:2608.11320 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace GrassmannScheme

private lemma natCast_qBinom (q n r : ℕ) :
    ((qBinom q n r : ℕ) : ℝ) = qBinom (q : ℝ) n r :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n r

private lemma pos_qBinom_real (q : ℕ) {n r : ℕ} (hr : r ≤ n) :
    (0 : ℝ) < qBinom (q : ℝ) n r := by
  rw [← natCast_qBinom]
  exact Nat.cast_pos.mpr (Nat.qBinom_pos q hr)

/-! ### 1. Point indicators, hyperplane indicators, and Boolean complements -/

section Indicators

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Indicator vector in `GrassmannScheme.Space F V k` of the set of $k$-subspaces containing
a fixed vector $x \in V$. -/
noncomputable def pointIndicator (x : V) (k : ℕ) : Space F V k :=
  WithLp.toLp 2 fun A : Grassmannian F k V ↦
    ({ U : Submodule F V | x ∈ U }.indicator 1 A.submodule : ℝ)

/-- Definitional unfolding of `GrassmannScheme.pointIndicator`. -/
theorem pointIndicator_def (x : V) (k : ℕ) :
    pointIndicator (F := F) x k =
      WithLp.toLp 2 fun A : Grassmannian F k V ↦
        ({ U : Submodule F V | x ∈ U }.indicator 1 A.submodule : ℝ) := by
  rfl

/-- Coordinate evaluation of `GrassmannScheme.pointIndicator`. -/
@[simp, grind =]
theorem pointIndicator_apply (x : V) (k : ℕ) (A : Grassmannian F k V) :
    pointIndicator x k A = ({ U : Submodule F V | x ∈ U }.indicator 1 A.submodule : ℝ) := by
  rfl

/-- Evaluation of `GrassmannScheme.pointIndicator` when $x \in A$. -/
theorem pointIndicator_apply_of_mem {x : V} {k : ℕ} {A : Grassmannian F k V}
    (hx : x ∈ A.submodule) : pointIndicator x k A = 1 :=
  Set.indicator_of_mem hx 1

/-- Evaluation of `GrassmannScheme.pointIndicator` when $x \notin A$. -/
theorem pointIndicator_apply_of_notMem {x : V} {k : ℕ} {A : Grassmannian F k V}
    (hx : x ∉ A.submodule) : pointIndicator x k A = 0 :=
  Set.indicator_of_notMem hx 1

/-- Decidable `if`-expression form of `GrassmannScheme.pointIndicator`. -/
theorem pointIndicator_apply_ite (x : V) (k : ℕ) (A : Grassmannian F k V)
    [Decidable (x ∈ A.submodule)] :
    pointIndicator x k A = if x ∈ A.submodule then 1 else 0 := by
  by_cases hx : x ∈ A.submodule <;> simp [hx]

/-- Every coordinate of `GrassmannScheme.pointIndicator` lies in $\{0, 1\}$. -/
theorem pointIndicator_zero_or_one (x : V) (k : ℕ) (A : Grassmannian F k V) :
    pointIndicator x k A = 0 ∨ pointIndicator x k A = 1 := by
  by_cases hx : x ∈ A.submodule <;> simp [hx]

/-- Indicator vector in `GrassmannScheme.Space F V k` of the set of $k$-subspaces contained
in a fixed subspace $W \le V$. -/
noncomputable def hyperplaneIndicator (W : Submodule F V) (k : ℕ) : Space F V k :=
  WithLp.toLp 2 fun A : Grassmannian F k V ↦
    ({ U : Submodule F V | U ≤ W }.indicator 1 A.submodule : ℝ)

/-- Definitional unfolding of `GrassmannScheme.hyperplaneIndicator`. -/
theorem hyperplaneIndicator_def (W : Submodule F V) (k : ℕ) :
    hyperplaneIndicator W k =
      WithLp.toLp 2 fun A : Grassmannian F k V ↦
        ({ U : Submodule F V | U ≤ W }.indicator 1 A.submodule : ℝ) := by
  rfl

/-- Coordinate evaluation of `GrassmannScheme.hyperplaneIndicator`. -/
@[simp, grind =]
theorem hyperplaneIndicator_apply (W : Submodule F V) (k : ℕ) (A : Grassmannian F k V) :
    hyperplaneIndicator W k A =
      ({ U : Submodule F V | U ≤ W }.indicator 1 A.submodule : ℝ) := by
  rfl

/-- Evaluation of `GrassmannScheme.hyperplaneIndicator` when $A \le W$. -/
theorem hyperplaneIndicator_apply_of_le {W : Submodule F V} {k : ℕ} {A : Grassmannian F k V}
    (hAW : A.submodule ≤ W) : hyperplaneIndicator W k A = 1 :=
  Set.indicator_of_mem hAW 1

/-- Evaluation of `GrassmannScheme.hyperplaneIndicator` when $A \not\le W$. -/
theorem hyperplaneIndicator_apply_of_not_le {W : Submodule F V} {k : ℕ} {A : Grassmannian F k V}
    (hAW : ¬ A.submodule ≤ W) : hyperplaneIndicator W k A = 0 :=
  Set.indicator_of_notMem hAW 1

/-- Decidable `if`-expression form of `GrassmannScheme.hyperplaneIndicator`. -/
theorem hyperplaneIndicator_apply_ite (W : Submodule F V) (k : ℕ) (A : Grassmannian F k V)
    [Decidable (A.submodule ≤ W)] :
    hyperplaneIndicator W k A = if A.submodule ≤ W then 1 else 0 := by
  by_cases hAW : A.submodule ≤ W <;> simp [hAW]

/-- Every coordinate of `GrassmannScheme.hyperplaneIndicator` lies in $\{0, 1\}$. -/
theorem hyperplaneIndicator_zero_or_one (W : Submodule F V) (k : ℕ) (A : Grassmannian F k V) :
    hyperplaneIndicator W k A = 0 ∨ hyperplaneIndicator W k A = 1 := by
  by_cases hAW : A.submodule ≤ W <;> simp [hAW]

section InclusionSubspace

variable [Fintype V]

/-- Explicit line-weight preimage under `inclOpAdj 1 k` for `GrassmannScheme.pointIndicator`
when $x \ne 0$: `inclOpAdj 1 k (pointIndicator x 1) = pointIndicator x k`. -/
theorem pointIndicator_eq_inclOpAdj {x : V} (hx : x ≠ 0) (k : ℕ) :
    inclOpAdj (F := F) (V := V) 1 k (pointIndicator x 1) = pointIndicator x k := by
  classical
  let L₀ : Grassmannian F 1 V := ⟨F ∙ x, Module.Finite.of_finite, finrank_span_singleton hx⟩
  ext A
  rw [inclOpAdj_apply_filter]
  have huniq : ∀ L ∈ Finset.univ.filter
      (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule), L ≠ L₀ →
      pointIndicator x 1 L = 0 := by
    intro L _ hne
    refine pointIndicator_apply_of_notMem fun hxL ↦ hne ?_
    have hle : L₀.submodule ≤ L.submodule :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL)
    exact Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
      (L₀.finrank_submodule.trans L.finrank_submodule.symm)).symm
  by_cases hxA : x ∈ A.submodule
  · have hL₀_mem : L₀ ∈ Finset.univ.filter
        (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxA)⟩
    rw [Finset.sum_eq_single L₀ (fun L hL hne ↦ huniq L hL hne) (fun h ↦ absurd hL₀_mem h),
      pointIndicator_apply_of_mem (Submodule.mem_span_singleton_self x),
      pointIndicator_apply_of_mem hxA]
  · rw [pointIndicator_apply_of_notMem hxA]
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    exact pointIndicator_apply_of_notMem fun hxL ↦ hxA ((Finset.mem_filter.mp hL).2 hxL)

/-- For any nonzero $x \in V$ over any division ring $F$ and finite $F$-module $V$,
`GrassmannScheme.pointIndicator x k` belongs to the degree-$1$ inclusion subspace
`inclSubspace k 1`. -/
theorem pointIndicator_mem_inclSubspace_one {x : V} (hx : x ≠ 0) (k : ℕ) :
    pointIndicator (F := F) x k ∈ inclSubspace k 1 :=
  ⟨pointIndicator x 1, pointIndicator_eq_inclOpAdj hx k⟩

private lemma card_lines_in_grassmannian [Fintype F] {k : ℕ} (A : Grassmannian F k V)
    [DecidablePred fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule] :
    (Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule)).card =
      qBinom (Fintype.card F) k 1 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hbij :
      (Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule)).card =
        (Finset.univ.filter (fun U : Submodule F V ↦ U ≤ A.submodule ∧
          Module.finrank F U = 1)).card := by
    refine Finset.card_bij (fun L _ ↦ L.submodule)
      (fun L hL ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2, L.finrank_submodule⟩)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun U hU ↦ ?_)
    have h := (Finset.mem_filter.mp hU).2
    exact ⟨⟨U, Module.Finite.of_finite, h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
  rw [hbij, Submodule.card_le_and_finrank_eq A.submodule 1, A.finrank_submodule]

/-- Explicit line-weight preimage under `inclOpAdj 1 k` for the constant vector `1` when
$1 \le k$. -/
theorem ones_eq_inclOpAdj [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    inclOpAdj (F := F) (V := V) 1 k
        (WithLp.toLp 2 fun _ : Grassmannian F 1 V ↦ (qBinom (Fintype.card F) k 1 : ℝ)⁻¹) =
      WithLp.toLp 2 fun _ : Grassmannian F k V ↦ (1 : ℝ) := by
  classical
  ext A
  rw [inclOpAdj_apply_filter, Finset.sum_const, card_lines_in_grassmannian A, nsmul_eq_mul,
    natCast_qBinom]
  exact mul_inv_cancel₀ (pos_qBinom_real (Fintype.card F) hk).ne'

/-- Every constant vector in `GrassmannScheme.Space F V k` lies in `inclSubspace k 1` when
$1 \le k$. -/
theorem const_mem_inclSubspace_one [Finite F] {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (WithLp.toLp 2 fun _ : Grassmannian F k V ↦ c) ∈ inclSubspace k 1 :=
  inclSubspace_mono (Nat.zero_le 1) hk (mem_inclSubspace_zero_iff.mpr ⟨c, fun _ ↦ rfl⟩)

/-- For $1 \le k$, the degree-$1$ inclusion subspace `inclSubspace k 1` is closed under Boolean
complementation $f \mapsto \mathbf{1} - f$. -/
theorem one_sub_mem_inclSubspace_one [Finite F] {k : ℕ} (hk : 1 ≤ k) {f : Space F V k}
    (hf : f ∈ inclSubspace k 1) :
    (WithLp.toLp 2 fun A : Grassmannian F k V ↦ 1 - f A) ∈ inclSubspace k 1 := by
  have heq : (WithLp.toLp 2 fun A : Grassmannian F k V ↦ 1 - f A) =
      (WithLp.toLp 2 fun _ : Grassmannian F k V ↦ (1 : ℝ)) - f := by
    ext A; rfl
  rw [heq]
  exact Submodule.sub_mem _ (const_mem_inclSubspace_one hk 1) hf

/-- Explicit line-weight preimage under `inclOpAdj 1 k` for `GrassmannScheme.hyperplaneIndicator`
over a finite division ring $F$ when $\dim_F W + 1 = \dim_F V$ and $1 \le k$. -/
theorem hyperplaneIndicator_eq_inclOpAdj [Fintype F] {W : Submodule F V}
    (hW : Module.finrank F W + 1 = Module.finrank F V) {k : ℕ} (hk : 1 ≤ k)
    [DecidablePred fun L : Grassmannian F 1 V ↦ L.submodule ≤ W] :
    inclOpAdj (F := F) (V := V) 1 k
        (WithLp.toLp 2 fun L : Grassmannian F 1 V ↦
          if L.submodule ≤ W then (qBinom (Fintype.card F) k 1 : ℝ)⁻¹
          else (qBinom (Fintype.card F) k 1 : ℝ)⁻¹ - (Fintype.card F : ℝ)⁻¹ ^ (k - 1)) =
      hyperplaneIndicator W k := by
  classical
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqk_pos : (0 : ℝ) < qBinom (q : ℝ) k 1 := pos_qBinom_real q hk
  ext A
  rw [inclOpAdj_apply_filter, hyperplaneIndicator_apply_ite]
  by_cases hAW : A.submodule ≤ W
  · simp only [hAW, ↓reduceIte]
    have hsum :
        ∑ L ∈ Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule),
          (if L.submodule ≤ W then (qBinom q k 1 : ℝ)⁻¹
            else (qBinom q k 1 : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ (k - 1)) =
        ∑ _L ∈ Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule),
          (qBinom q k 1 : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun L hL ↦ by
        simp [(Finset.mem_filter.mp hL).2.trans hAW]
    rw [hsum, Finset.sum_const, card_lines_in_grassmannian A, nsmul_eq_mul, natCast_qBinom,
      mul_inv_cancel₀ hqk_pos.ne']
  · simp only [hAW, ↓reduceIte]
    have hsup_dim : Module.finrank F ↥(A.submodule ⊔ W) = Module.finrank F V := by
      have hlt : W < A.submodule ⊔ W :=
        lt_of_le_of_ne le_sup_right fun heq ↦ hAW (heq ▸ le_sup_left)
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
      have hdim_le := Submodule.finrank_le (A.submodule ⊔ W)
      omega
    have hinf_dim : Module.finrank F ↥(A.submodule ⊓ W) = k - 1 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq A.submodule W
      rw [A.finrank_submodule, hsup_dim] at hmod
      omega
    let S_all := Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule)
    let S_in := Finset.univ.filter
      (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule ∧ L.submodule ≤ W)
    let S_out := Finset.univ.filter
      (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule ∧ ¬ L.submodule ≤ W)
    have hunion : S_all = S_in ∪ S_out := by
      ext L; simp only [S_all, S_in, S_out, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      tauto
    have hdisj : Disjoint S_in S_out :=
      Finset.disjoint_left.mpr fun L h1 h2 ↦ (Finset.mem_filter.mp h2).2.2
        (Finset.mem_filter.mp h1).2.2
    have hcard_all : S_all.card = qBinom q k 1 := card_lines_in_grassmannian A
    have hcard_in : S_in.card = qBinom q (k - 1) 1 := by
      rw [← hinf_dim, ← Submodule.card_le_and_finrank_eq (A.submodule ⊓ W) 1]
      refine Finset.card_bij (fun L _ ↦ L.submodule)
        (fun L hL ↦ by
          have h := (Finset.mem_filter.mp hL).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_inf h.1 h.2, L.finrank_submodule⟩)
        (fun _ _ _ _ h ↦ Grassmannian.ext h)
        (fun U hU ↦ by
          have h := (Finset.mem_filter.mp hU).2
          exact ⟨⟨U, Module.Finite.of_finite, h.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.trans inf_le_left,
              h.1.trans inf_le_right⟩, rfl⟩)
    have hstep : qBinom q k 1 = q ^ (k - 1) + qBinom q (k - 1) 1 := by
      simpa [show k - 1 + 1 = k by omega, qBinom_zero_right, mul_one] using
        qBinom_succ_succ_dual q (k - 1) 0
    have hcard_out : S_out.card = q ^ (k - 1) := by
      have hadd : S_all.card = S_in.card + S_out.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      omega
    have hsum_in : ∑ L ∈ S_in, (if L.submodule ≤ W then (qBinom q k 1 : ℝ)⁻¹
        else (qBinom q k 1 : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ (k - 1)) =
        (S_in.card : ℝ) * (qBinom q k 1 : ℝ)⁻¹ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun L hL ↦ by simp [(Finset.mem_filter.mp hL).2.2]
    have hsum_out : ∑ L ∈ S_out, (if L.submodule ≤ W then (qBinom q k 1 : ℝ)⁻¹
        else (qBinom q k 1 : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ (k - 1)) =
        (S_out.card : ℝ) * ((qBinom q k 1 : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ (k - 1)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun L hL ↦ by simp [(Finset.mem_filter.mp hL).2.2]
    change ∑ L ∈ S_all, _ = 0
    rw [hunion, Finset.sum_union hdisj, hsum_in, hsum_out, hcard_in, hcard_out]
    have hstepR : qBinom (q : ℝ) k 1 = (q : ℝ) ^ (k - 1) + qBinom (q : ℝ) (k - 1) 1 := by
      rw [← natCast_qBinom, ← natCast_qBinom]
      exact_mod_cast hstep
    rw [natCast_qBinom, Nat.cast_pow]
    have hmul_inv : (q : ℝ) ^ (k - 1) * (q : ℝ)⁻¹ ^ (k - 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
    calc qBinom (q : ℝ) (k - 1) 1 * (qBinom (q : ℝ) k 1)⁻¹ +
          (q : ℝ) ^ (k - 1) * ((qBinom (q : ℝ) k 1)⁻¹ - (q : ℝ)⁻¹ ^ (k - 1))
        = ((q : ℝ) ^ (k - 1) + qBinom (q : ℝ) (k - 1) 1) * (qBinom (q : ℝ) k 1)⁻¹ -
            (q : ℝ) ^ (k - 1) * (q : ℝ)⁻¹ ^ (k - 1) := by ring
      _ = qBinom (q : ℝ) k 1 * (qBinom (q : ℝ) k 1)⁻¹ - 1 := by rw [← hstepR, hmul_inv]
      _ = 0 := by rw [mul_inv_cancel₀ hqk_pos.ne', sub_self]

/-- For any hyperplane $W \le V$ ($\dim_F W + 1 = \dim_F V$) over a finite division ring $F$ and
any $1 \le k$, `GrassmannScheme.hyperplaneIndicator W k` belongs to the degree-$1$ inclusion
subspace `inclSubspace k 1`. -/
theorem hyperplaneIndicator_mem_inclSubspace_one [Finite F] {W : Submodule F V}
    (hW : Module.finrank F W + 1 = Module.finrank F V) {k : ℕ} (hk : 1 ≤ k) :
    hyperplaneIndicator W k ∈ inclSubspace k 1 := by
  cases nonempty_fintype F
  classical
  exact ⟨_, hyperplaneIndicator_eq_inclOpAdj hW hk⟩

end InclusionSubspace

end Indicators

/-! ### 2. Grassmannian duality and dual space transport -/

section Duality

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Canonical projective duality bijection between $\mathrm{Gr}_F(k, V)$ and
$\mathrm{Gr}_F(\dim_F V - k, V^*)$ sending $A$ to `A.submodule.dualAnnihilator`, valid for all
$k \le \dim_F V$. -/
noncomputable def dualAnnihilatorEquiv (k : ℕ) (hk : k ≤ Module.finrank F V) :
    Grassmannian F k V ≃ Grassmannian F (Module.finrank F V - k) (Module.Dual F V) where
  toFun A := ⟨A.submodule.dualAnnihilator, inferInstance, by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq A.submodule
    rw [A.finrank_submodule] at h
    omega⟩
  invFun B := ⟨B.submodule.dualCoannihilator, inferInstance, by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq B.submodule
    rw [B.finrank_submodule] at h
    omega⟩
  left_inv A := Grassmannian.ext Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv B := Grassmannian.ext Subspace.dualCoannihilator_dualAnnihilator_eq

/-- The underlying submodule of `GrassmannScheme.dualAnnihilatorEquiv k hk A` is
`A.submodule.dualAnnihilator`. -/
@[simp, grind =]
theorem dualAnnihilatorEquiv_submodule (k : ℕ) (hk : k ≤ Module.finrank F V)
    (A : Grassmannian F k V) :
    (dualAnnihilatorEquiv k hk A).submodule = A.submodule.dualAnnihilator := by
  rfl

/-- The underlying submodule of `(GrassmannScheme.dualAnnihilatorEquiv k hk).symm B` is
`B.submodule.dualCoannihilator`. -/
@[simp, grind =]
theorem dualAnnihilatorEquiv_symm_submodule (k : ℕ) (hk : k ≤ Module.finrank F V)
    (B : Grassmannian F (Module.finrank F V - k) (Module.Dual F V)) :
    ((dualAnnihilatorEquiv k hk).symm B).submodule = B.submodule.dualCoannihilator := by
  rfl

/-- `GrassmannScheme.dualAnnihilatorEquiv` reverses subspace inclusion. -/
theorem dualAnnihilatorEquiv_le_iff {k : ℕ} (hk : k ≤ Module.finrank F V)
    (A B : Grassmannian F k V) :
    (dualAnnihilatorEquiv k hk B).submodule ≤ (dualAnnihilatorEquiv k hk A).submodule ↔
      A.submodule ≤ B.submodule := by
  simp only [dualAnnihilatorEquiv_submodule, Subspace.dualAnnihilator_le_dualAnnihilator_iff]

/-- Linear isomorphism between `GrassmannScheme.Space F V k` and
`GrassmannScheme.Space F (Module.Dual F V) (Module.finrank F V - k)` induced by precomposition with
`(dualAnnihilatorEquiv k hk).symm`. -/
noncomputable def dualSpaceMap (k : ℕ) (hk : k ≤ Module.finrank F V) :
    Space F V k ≃ₗ[ℝ] Space F (Module.Dual F V) (Module.finrank F V - k) where
  toFun f := WithLp.toLp 2 fun B ↦ f ((dualAnnihilatorEquiv k hk).symm B)
  invFun g := WithLp.toLp 2 fun A ↦ g (dualAnnihilatorEquiv k hk A)
  left_inv f := by ext A; simp
  right_inv g := by ext B; simp
  map_add' f₁ f₂ := by ext B; rfl
  map_smul' c f := by ext B; rfl

/-- Definitional unfolding of `GrassmannScheme.dualSpaceMap`. -/
theorem dualSpaceMap_def (k : ℕ) (hk : k ≤ Module.finrank F V) (f : Space F V k) :
    dualSpaceMap k hk f =
      WithLp.toLp 2 fun B ↦ f ((dualAnnihilatorEquiv k hk).symm B) := by
  rfl

/-- Coordinate evaluation of `GrassmannScheme.dualSpaceMap`. -/
@[simp, grind =]
theorem dualSpaceMap_apply (k : ℕ) (hk : k ≤ Module.finrank F V) (f : Space F V k)
    (B : Grassmannian F (Module.finrank F V - k) (Module.Dual F V)) :
    dualSpaceMap k hk f B = f ((dualAnnihilatorEquiv k hk).symm B) := by
  rfl

/-- Coordinate evaluation of `(GrassmannScheme.dualSpaceMap k hk).symm`. -/
@[simp, grind =]
theorem dualSpaceMap_symm_apply (k : ℕ) (hk : k ≤ Module.finrank F V)
    (g : Space F (Module.Dual F V) (Module.finrank F V - k)) (A : Grassmannian F k V) :
    (dualSpaceMap k hk).symm g A = g (dualAnnihilatorEquiv k hk A) := by
  rfl

/-- Evaluation of `GrassmannScheme.dualSpaceMap` at `dualAnnihilatorEquiv k hk A`. -/
theorem dualSpaceMap_apply_equiv (k : ℕ) (hk : k ≤ Module.finrank F V) (f : Space F V k)
    (A : Grassmannian F k V) :
    dualSpaceMap k hk f (dualAnnihilatorEquiv k hk A) = f A := by
  simp

/-- `GrassmannScheme.dualSpaceMap` preserves $\{0, 1\}$-valuedness of functions. -/
theorem dualSpaceMap_zero_or_one_iff {k : ℕ} (hk : k ≤ Module.finrank F V) (f : Space F V k) :
    (∀ B, dualSpaceMap k hk f B = 0 ∨ dualSpaceMap k hk f B = 1) ↔
      (∀ A, f A = 0 ∨ f A = 1) := by
  refine ⟨fun h A ↦ ?_, fun h B ↦ h _⟩
  simpa using h (dualAnnihilatorEquiv k hk A)

/-- `GrassmannScheme.dualSpaceMap` commutes with Boolean complementation
$f \mapsto \mathbf{1} - f$. -/
theorem dualSpaceMap_one_sub {k : ℕ} (hk : k ≤ Module.finrank F V) (f : Space F V k) :
    dualSpaceMap k hk (WithLp.toLp 2 fun A ↦ 1 - f A) =
      WithLp.toLp 2 fun B ↦ 1 - dualSpaceMap k hk f B := by
  ext B; rfl

/-- The inverse of `GrassmannScheme.dualSpaceMap` commutes with Boolean complementation
$g \mapsto \mathbf{1} - g$. -/
theorem dualSpaceMap_symm_one_sub {k : ℕ} (hk : k ≤ Module.finrank F V)
    (g : Space F (Module.Dual F V) (Module.finrank F V - k)) :
    (dualSpaceMap k hk).symm (WithLp.toLp 2 fun B ↦ 1 - g B) =
      WithLp.toLp 2 fun A ↦ 1 - (dualSpaceMap k hk).symm g A := by
  ext A; rfl

private lemma exists_span_eq_of_finrank_one {U : Type*} [AddCommGroup U] [Module F U]
    {S : Submodule F U} (hS : Module.finrank F S = 1) :
    ∃ u : U, u ≠ 0 ∧ F ∙ u = S := by
  have : FiniteDimensional F S := Module.finite_of_finrank_pos (by omega)
  have hne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hS; omega
  obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨u, hu0, Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huS))
    (by rw [finrank_span_singleton hu0, hS])⟩

/-- Under `GrassmannScheme.dualSpaceMap`, a point indicator `pointIndicator x k` ($x \ne 0$) maps to
the hyperplane indicator of `(F ∙ x).dualAnnihilator`. -/
theorem dualSpaceMap_pointIndicator {k : ℕ} (hk : k ≤ Module.finrank F V) {x : V} (hx : x ≠ 0) :
    Module.finrank F (F ∙ x).dualAnnihilator + 1 =
        Module.finrank F (Module.Dual F V) ∧
      dualSpaceMap k hk (pointIndicator x k) =
        hyperplaneIndicator (F ∙ x).dualAnnihilator (Module.finrank F V - k) := by
  have hdim :
      Module.finrank F (F ∙ x).dualAnnihilator + 1 = Module.finrank F (Module.Dual F V) := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (F ∙ x)
    rw [finrank_span_singleton hx, ← Subspace.dual_finrank_eq (K := F) (V := V)] at h
    omega
  refine ⟨hdim, ?_⟩
  ext B
  rw [dualSpaceMap_apply]
  have hiff : x ∈ ((dualAnnihilatorEquiv k hk).symm B).submodule ↔
      B.submodule ≤ (F ∙ x).dualAnnihilator := by
    rw [dualAnnihilatorEquiv_symm_submodule, ← Submodule.span_singleton_le_iff_mem,
      ← Submodule.le_dualAnnihilator_iff_le_dualCoannihilator]
  by_cases hmem : B.submodule ≤ (F ∙ x).dualAnnihilator
  · rw [pointIndicator_apply_of_mem (hiff.mpr hmem), hyperplaneIndicator_apply_of_le hmem]
  · rw [pointIndicator_apply_of_notMem (mt hiff.mp hmem),
      hyperplaneIndicator_apply_of_not_le hmem]

/-- Under `(GrassmannScheme.dualSpaceMap k hk).symm`, a point indicator `pointIndicator φ (n - k)`
($\varphi \ne 0$) maps to the hyperplane indicator of `LinearMap.ker φ`. -/
theorem dualSpaceMap_symm_pointIndicator {k : ℕ} (hk : k ≤ Module.finrank F V)
    {φ : Module.Dual F V} (hφ : φ ≠ 0) :
    Module.finrank F (LinearMap.ker φ) + 1 = Module.finrank F V ∧
      (dualSpaceMap k hk).symm (pointIndicator φ (Module.finrank F V - k)) =
        hyperplaneIndicator (LinearMap.ker φ) k := by
  have hrange : LinearMap.range φ = ⊤ := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hφ
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (φ v)⁻¹) • v, ?_⟩
    simp [mul_assoc, inv_mul_cancel₀ hv]
  have hdim : Module.finrank F (LinearMap.ker φ) + 1 = Module.finrank F V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at hrn
    omega
  refine ⟨hdim, ?_⟩
  ext A
  rw [dualSpaceMap_symm_apply]
  have hiff : φ ∈ (dualAnnihilatorEquiv k hk A).submodule ↔ A.submodule ≤ LinearMap.ker φ := by
    rw [dualAnnihilatorEquiv_submodule, Submodule.mem_dualAnnihilator]
    rfl
  by_cases hle : A.submodule ≤ LinearMap.ker φ
  · rw [pointIndicator_apply_of_mem (hiff.mpr hle), hyperplaneIndicator_apply_of_le hle]
  · rw [pointIndicator_apply_of_notMem (mt hiff.mp hle), hyperplaneIndicator_apply_of_not_le hle]

private lemma dualSpaceMap_hyperplaneIndicator_of_span {k : ℕ} (hk : k ≤ Module.finrank F V)
    {W : Submodule F V} {φ : Module.Dual F V} (hspan : F ∙ φ = W.dualAnnihilator) :
    dualSpaceMap k hk (hyperplaneIndicator W k) =
      pointIndicator φ (Module.finrank F V - k) := by
  ext B
  rw [dualSpaceMap_apply]
  have hiff : ((dualAnnihilatorEquiv k hk).symm B).submodule ≤ W ↔ φ ∈ B.submodule := by
    rw [dualAnnihilatorEquiv_symm_submodule, ← Submodule.span_singleton_le_iff_mem, hspan]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have ha := Submodule.dualAnnihilator_anti h
      rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at ha
    · have hc := Submodule.dualCoannihilator_anti h
      rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hc
  by_cases hmem : φ ∈ B.submodule
  · rw [hyperplaneIndicator_apply_of_le (hiff.mpr hmem), pointIndicator_apply_of_mem hmem]
  · rw [hyperplaneIndicator_apply_of_not_le (mt hiff.mp hmem),
      pointIndicator_apply_of_notMem hmem]

private lemma dualSpaceMap_symm_hyperplaneIndicator_of_span {k : ℕ} (hk : k ≤ Module.finrank F V)
    {Λ : Submodule F (Module.Dual F V)} {x : V} (hspan : F ∙ x = Λ.dualCoannihilator) :
    (dualSpaceMap k hk).symm (hyperplaneIndicator Λ (Module.finrank F V - k)) =
      pointIndicator x k := by
  ext A
  rw [dualSpaceMap_symm_apply]
  have hiff : (dualAnnihilatorEquiv k hk A).submodule ≤ Λ ↔ x ∈ A.submodule := by
    rw [dualAnnihilatorEquiv_submodule, ← Submodule.span_singleton_le_iff_mem, hspan]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hc := Submodule.dualCoannihilator_anti h
      rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hc
    · have ha := Submodule.dualAnnihilator_anti h
      rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at ha
  by_cases hmem : x ∈ A.submodule
  · rw [hyperplaneIndicator_apply_of_le (hiff.mpr hmem), pointIndicator_apply_of_mem hmem]
  · rw [hyperplaneIndicator_apply_of_not_le (mt hiff.mp hmem),
      pointIndicator_apply_of_notMem hmem]

/-- Under `GrassmannScheme.dualSpaceMap`, a hyperplane indicator `hyperplaneIndicator W k`
($\dim_F W + 1 = \dim_F V$) maps to a point indicator `pointIndicator φ (dim_F V - k)` for some
$\varphi \ne 0$. -/
theorem dualSpaceMap_hyperplaneIndicator {k : ℕ} (hk : k ≤ Module.finrank F V)
    {W : Submodule F V} (hW : Module.finrank F W + 1 = Module.finrank F V) :
    ∃ φ : Module.Dual F V, φ ≠ 0 ∧
      dualSpaceMap k hk (hyperplaneIndicator W k) =
        pointIndicator φ (Module.finrank F V - k) := by
  have hdim_ann : Module.finrank F W.dualAnnihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  obtain ⟨φ, hφ_ne, hspan⟩ := exists_span_eq_of_finrank_one (F := F) hdim_ann
  exact ⟨φ, hφ_ne, dualSpaceMap_hyperplaneIndicator_of_span hk hspan⟩

/-- Under `(GrassmannScheme.dualSpaceMap k hk).symm`, a hyperplane indicator
`hyperplaneIndicator Λ (dim_F V - k)` ($\dim_F \Lambda + 1 = \dim_F V^*$) maps to a point
indicator `pointIndicator x k` for some $x \ne 0$. -/
theorem dualSpaceMap_symm_hyperplaneIndicator {k : ℕ} (hk : k ≤ Module.finrank F V)
    {Λ : Submodule F (Module.Dual F V)}
    (hΛ : Module.finrank F Λ + 1 = Module.finrank F (Module.Dual F V)) :
    ∃ x : V, x ≠ 0 ∧
      (dualSpaceMap k hk).symm (hyperplaneIndicator Λ (Module.finrank F V - k)) =
        pointIndicator x k := by
  have hdim_co : Module.finrank F Λ.dualCoannihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq Λ
    rw [Subspace.dual_finrank_eq] at hΛ
    omega
  obtain ⟨x, hx_ne, hspan⟩ := exists_span_eq_of_finrank_one (F := F) hdim_co
  exact ⟨x, hx_ne, dualSpaceMap_symm_hyperplaneIndicator_of_span hk hspan⟩

/-- Under `GrassmannScheme.dualSpaceMap`, `pointIndicator x k + hyperplaneIndicator W k` with
$x \notin W$ maps to `pointIndicator φ (dim_F V - k) + hyperplaneIndicator Λ (dim_F V - k)` with
$\varphi \notin \Lambda$. -/
theorem dualSpaceMap_point_add_hyperplaneIndicator {k : ℕ} (hk : k ≤ Module.finrank F V)
    {x : V} {W : Submodule F V} (hW : Module.finrank F W + 1 = Module.finrank F V)
    (hxW : x ∉ W) :
    ∃ (φ : Module.Dual F V) (Λ : Submodule F (Module.Dual F V)),
      Module.finrank F Λ + 1 = Module.finrank F (Module.Dual F V) ∧ φ ∉ Λ ∧
      dualSpaceMap k hk (pointIndicator x k + hyperplaneIndicator W k) =
        pointIndicator φ (Module.finrank F V - k) +
          hyperplaneIndicator Λ (Module.finrank F V - k) := by
  have hx0 : x ≠ 0 := fun h ↦ hxW (h ▸ W.zero_mem)
  obtain ⟨hΛ_dim, hpt⟩ := dualSpaceMap_pointIndicator hk hx0
  have hdim_ann : Module.finrank F W.dualAnnihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  obtain ⟨φ, -, hspan⟩ := exists_span_eq_of_finrank_one (F := F) hdim_ann
  have hhyp := dualSpaceMap_hyperplaneIndicator_of_span hk hspan
  have hφ_not : φ ∉ (F ∙ x).dualAnnihilator := by
    intro hmem
    have hφx : φ x = 0 :=
      (Submodule.mem_dualAnnihilator φ).mp hmem x (Submodule.mem_span_singleton_self x)
    apply hxW
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ψ hψ
    rw [← hspan, Submodule.mem_span_singleton] at hψ
    obtain ⟨c, rfl⟩ := hψ
    simp [hφx]
  refine ⟨φ, (F ∙ x).dualAnnihilator, hΛ_dim, hφ_not, ?_⟩
  rw [map_add, hpt, hhyp, add_comm]

/-- Under `(GrassmannScheme.dualSpaceMap k hk).symm`,
`pointIndicator φ (dim_F V - k) + hyperplaneIndicator Λ (dim_F V - k)` with $\varphi \notin \Lambda$
maps to `pointIndicator x k + hyperplaneIndicator W k` with $x \notin W$. -/
theorem dualSpaceMap_symm_point_add_hyperplaneIndicator {k : ℕ} (hk : k ≤ Module.finrank F V)
    {φ : Module.Dual F V} {Λ : Submodule F (Module.Dual F V)}
    (hΛ : Module.finrank F Λ + 1 = Module.finrank F (Module.Dual F V)) (hφΛ : φ ∉ Λ) :
    ∃ (x : V) (W : Submodule F V),
      Module.finrank F W + 1 = Module.finrank F V ∧ x ∉ W ∧
      (dualSpaceMap k hk).symm
          (pointIndicator φ (Module.finrank F V - k) +
            hyperplaneIndicator Λ (Module.finrank F V - k)) =
        pointIndicator x k + hyperplaneIndicator W k := by
  have hφ0 : φ ≠ 0 := fun h ↦ hφΛ (h ▸ Λ.zero_mem)
  obtain ⟨hW_dim, hpt⟩ := dualSpaceMap_symm_pointIndicator hk hφ0
  have hdim_co : Module.finrank F Λ.dualCoannihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq Λ
    rw [Subspace.dual_finrank_eq] at hΛ
    omega
  obtain ⟨x, -, hspan⟩ := exists_span_eq_of_finrank_one (F := F) hdim_co
  have hhyp := dualSpaceMap_symm_hyperplaneIndicator_of_span hk hspan
  have hx_not : x ∉ LinearMap.ker φ := by
    intro hxker
    have hφx : φ x = 0 := LinearMap.mem_ker.mp hxker
    apply hφΛ
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Λ), Submodule.mem_dualAnnihilator]
    intro y hy
    rw [← hspan, Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    simp [hφx]
  refine ⟨x, LinearMap.ker φ, hW_dim, hx_not, ?_⟩
  rw [map_add, hpt, hhyp, add_comm]

/-- Under `GrassmannScheme.dualSpaceMap`, the degree-$1$ inclusion subspace `inclSubspace k 1`
maps into `inclSubspace (dim_F V - k) 1` whenever $k + 1 \le \dim_F V$ over a finite field
$F$. -/
theorem dualSpaceMap_mem_inclSubspace_one [Finite F] [Fintype V] [Fintype (Module.Dual F V)]
    {k : ℕ} (hk : k + 1 ≤ Module.finrank F V) {f : Space F V k}
    (hf : f ∈ inclSubspace k 1) :
    dualSpaceMap k (by omega) f ∈ inclSubspace (Module.finrank F V - k) 1 := by
  classical
  obtain ⟨w, rfl⟩ := mem_inclSubspace_iff.mp hf
  have hdecomp : inclOpAdj (F := F) (V := V) 1 k w =
      ∑ L : Grassmannian F 1 V, w L • inclOpAdj 1 k (WithLp.toLp 2 fun M ↦
        if M = L then (1 : ℝ) else 0) := by
    have hw_sum : w = ∑ L : Grassmannian F 1 V,
        w L • WithLp.toLp 2 (fun M : Grassmannian F 1 V ↦ if M = L then (1 : ℝ) else 0) := by
      ext M
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      change w M = ∑ L : Grassmannian F 1 V, w L * if M = L then (1 : ℝ) else 0
      simp
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ ↦ map_smul _ _ _
  have hsingle (L : Grassmannian F 1 V) :
      ∃ x : V, x ≠ 0 ∧
        inclOpAdj (F := F) (V := V) 1 k
          (WithLp.toLp 2 fun M : Grassmannian F 1 V ↦ if M = L then (1 : ℝ) else 0) =
        pointIndicator x k := by
    obtain ⟨x, hxL, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (L.submodule_ne_bot_of_one_le le_rfl)
    refine ⟨x, hx0, ?_⟩
    have hpt1 : (WithLp.toLp 2 fun M : Grassmannian F 1 V ↦ if M = L then (1 : ℝ) else 0) =
        pointIndicator x 1 := by
      ext M
      rw [pointIndicator_apply_ite]
      have hiff : x ∈ M.submodule ↔ M = L := by
        refine ⟨fun hxM ↦ ?_, fun hML ↦ hML ▸ hxL⟩
        have hle : L.submodule ≤ M.submodule :=
          (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
            (by rw [finrank_span_singleton hx0, L.finrank_submodule])) ▸
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxM)
        exact Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
          (L.finrank_submodule.trans M.finrank_submodule.symm)).symm
      simp [hiff]
    rw [hpt1, pointIndicator_eq_inclOpAdj hx0 k]
  rw [hdecomp, map_sum]
  refine Submodule.sum_mem _ fun L _ ↦ ?_
  obtain ⟨x, hx0, hLx⟩ := hsingle L
  rw [map_smul, hLx]
  obtain ⟨hdim, hmap⟩ := dualSpaceMap_pointIndicator (F := F) (k := k) (by omega) hx0
  rw [hmap]
  have hk_dual : 1 ≤ Module.finrank F V - k := by omega
  exact Submodule.smul_mem _ _ (hyperplaneIndicator_mem_inclSubspace_one hdim hk_dual)

end Duality

end GrassmannScheme
