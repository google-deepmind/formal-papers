/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition
public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.Basic

import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.Index

/-!
# Maya Combinatorics and Rational Witnesses on the Sato Grassmannian

Over a field $K$, the order-profile Maya set $\mathcal{M}(W) = \{\mathrm{ord}_{\mathbb{Z}}(w) \mid
w \in W \setminus \{0\}\}$ encodes the filtration quotients and virtual dimension of every point
$W \in \mathrm{Gr}(K)$. This module establishes Maya-diagram combinatorics and explicit rational
non-vacuity and non-lattice witnesses, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `LaurentSeries.ratNonLatticeSatoWitness`: explicit index-zero non-lattice Sato subspace
  $\mathbb{Q} \cdot X^{-2} \oplus U_1(\mathbb{Q}) \in \mathrm{Gr}(\mathbb{Q})$.

## Main results

- **Order-profile Maya combinatorics**: `LaurentSeries.SatoGrassmannian.Ici_subset_mayaSet`,
  `LaurentSeries.SatoGrassmannian.disjoint_mayaSet_Iio`,
  `LaurentSeries.SatoGrassmannian.finrank_quotient_eq_natCard_mayaSet_Ico`,
  `LaurentSeries.SatoGrassmannian.finite_mayaSet_inter_Iio_zero`, and
  `LaurentSeries.SatoGrassmannian.finite_Ici_zero_diff_mayaSet`.
- **Combinatorial Maya index formula**: `LaurentSeries.SatoGrassmannian.index_eq_maya_card`.
- **Rational witnesses**: `LaurentSeries.not_isCommensurable_top_lattice_zero_rat`,
  `LaurentSeries.not_isSatoSubspace_polarSubmodule_rat`,
  `LaurentSeries.ratNonLatticeSatoWitness_def`, `LaurentSeries.mayaSet_ratNonLatticeSatoWitness`,
  `LaurentSeries.index_ratNonLatticeSatoWitness`,
  `LaurentSeries.ratNonLatticeSatoWitness_ne_ofLattice`, and
  `LaurentSeries.ratNonLatticeSatoWitness_ne_basePoint`.

## References

- E. Date, M. Jimbo, M. Kashiwara, and T. Miwa, *Transformation groups for soliton equations*,
  Physica D: Nonlinear Phenomena **4** (1982), no. 3, 343–365,
  `doi:10.1016/0167-2789(82)90041-0`.
- V. G. Kac, A. K. Raina, and N. Rozhkovskaya, *Bombay Lectures on Highest Weight Representations
  of Infinite Dimensional Lie Algebras*, 2nd ed., Advanced Series in Mathematical Physics **29**,
  World Scientific, Hackensack, NJ, 2013, `doi:10.1142/8882`, `ISBN 978-981-4522-18-2`.
- G. Segal and G. Wilson, *Loop groups and equations of KdV type*, Publications Mathématiques de
  l'IHÉS **61** (1985), 5–65, `doi:10.1007/bf02698802`.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge Studies in Advanced Mathematics
  **62**, Cambridge University Press, 1999, `doi:10.1017/cbo9780511609589`,
  `ISBN 978-0-521-56069-6`.
* Alexander Alexandrov, *On W-operators and superintegrability for dessins d'enfant*,
  arXiv:2212.10952 (2022) (source licensed under CC BY 4.0).
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

section MayaHelpers

variable {K : Type*} [Field K]

private lemma subsingleton_quotient_comap_of_le {W₁ W₂ : Submodule K K⸨X⸩} (h : W₁ ≤ W₂) :
    Subsingleton (W₁ ⧸ W₂.comap W₁.subtype) :=
  Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr h)

private lemma finrank_quotient_comap_eq_zero_of_le {W₁ W₂ : Submodule K K⸨X⸩} (h : W₁ ≤ W₂) :
    Module.finrank K (W₁ ⧸ W₂.comap W₁.subtype) = 0 := by
  have hsub : Subsingleton (W₁ ⧸ W₂.comap W₁.subtype) := subsingleton_quotient_comap_of_le h
  exact Module.finrank_zero_of_subsingleton

private lemma isCommensurable_of_le_of_finiteDimensional {W M : Submodule K K⸨X⸩} (hMW : M ≤ W)
    (hfin : FiniteDimensional K (W ⧸ M.comap W.subtype)) :
    IsCommensurable W M := by
  have hsub : Subsingleton (M ⧸ M.comap M.subtype) := subsingleton_quotient_comap_of_le le_rfl
  rw [isCommensurable_iff, inf_eq_right.mpr hMW]
  exact ⟨hfin, inferInstance⟩

end MayaHelpers

section MayaCombinatorics

variable {K : Type*} [Field K]

private lemma finrank_inf_lattice_step (W : Submodule K K⸨X⸩) (n : ℤ) :
    let M := W ⊓ TauCeti.LaurentSeries.lattice K K n
    let N := (TauCeti.LaurentSeries.lattice K K (n + 1)).comap M.subtype
    FiniteDimensional K (M ⧸ N) ∧
      Module.finrank K (M ⧸ N) = @ite _ (n ∈ mayaSet W) (Classical.dec _) 1 0 := by
  classical
  intro M N
  let φ : M →ₗ[K] K := (HahnSeries.coeff.linearMap n).comp M.subtype
  have hker : LinearMap.ker φ = N := by
    ext ⟨f, hfW, hfn⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.coe_subtype,
      HahnSeries.coeff.linearMap_apply, N, Submodule.mem_comap,
      TauCeti.LaurentSeries.mem_lattice_iff]
    refine ⟨fun h0 m hm ↦ ?_, fun hm ↦ hm n (Int.lt_succ n)⟩
    rcases lt_or_eq_of_le (Int.le_of_lt_add_one hm) with hlt | rfl
    · exact TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hfn hlt
    · exact h0
  let e : (M ⧸ N) ≃ₗ[K] LinearMap.range φ :=
    (Submodule.quotEquivOfEq N (LinearMap.ker φ) hker.symm).trans φ.quotKerEquivRange
  refine ⟨FiniteDimensional.of_injective e.toLinearMap e.injective, ?_⟩
  rw [e.finrank_eq]
  by_cases hn : n ∈ mayaSet W
  · rw [ite_eq_left hn]
    obtain ⟨w, hwW, hw0, hword⟩ := hn
    have hwn : w ∈ TauCeti.LaurentSeries.lattice K K n :=
      TauCeti.LaurentSeries.mem_lattice_iff.mpr fun m hm ↦
        coeff_eq_zero_of_lt_order (hword ▸ hm)
    have hφw : φ ⟨w, hwW, hwn⟩ ≠ 0 := by
      change w.coeff n ≠ 0; rw [← hword]; exact coeff_order_eq_zero.not.mpr hw0
    have htop : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']; intro c
      refine ⟨(c * (φ ⟨w, hwW, hwn⟩)⁻¹) • ⟨w, hwW, hwn⟩, ?_⟩
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφw, mul_one]
    rw [htop, finrank_top, Module.finrank_self]
  · rw [ite_eq_right hn]
    have hbot : LinearMap.range φ = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨⟨w, hwW, hwn⟩, rfl⟩
      change w.coeff n = 0; by_contra hne
      have hw0 : w ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hord : w.order = n := by
        apply le_antisymm (order_le_of_coeff_ne_zero hne)
        by_contra hlt
        exact coeff_order_eq_zero.not.mpr hw0
          (TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hwn (not_le.mp hlt))
      exact hn ⟨w, hwW, hw0, hord⟩
    rw [hbot, finrank_bot]

private lemma natCard_inter_Ico_eq_card_filter (s : Set ℤ) (a b : ℤ) [DecidablePred (· ∈ s)] :
    Nat.card ↥(s ∩ Set.Ico a b) = ((Finset.Ico a b).filter (· ∈ s)).card := by
  have hcoe : (((Finset.Ico a b).filter (· ∈ s) : Finset ℤ) : Set ℤ) = s ∩ Set.Ico a b := by
    ext m; simp [Set.mem_inter_iff, and_comm]
  rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma finrank_inf_lattice_add_nat (W : Submodule K K⸨X⸩) (a : ℤ) (k : ℕ) :
    FiniteDimensional K
      (↥(W ⊓ TauCeti.LaurentSeries.lattice K K a) ⧸
        (TauCeti.LaurentSeries.lattice K K (a + k)).comap
          (W ⊓ TauCeti.LaurentSeries.lattice K K a).subtype) ∧
      Module.finrank K
        (↥(W ⊓ TauCeti.LaurentSeries.lattice K K a) ⧸
          (TauCeti.LaurentSeries.lattice K K (a + k)).comap
            (W ⊓ TauCeti.LaurentSeries.lattice K K a).subtype) =
        Nat.card ↥(mayaSet W ∩ Set.Ico a (a + k)) := by
  classical
  induction k with
  | zero =>
    have hle : W ⊓ TauCeti.LaurentSeries.lattice K K a ≤
        TauCeti.LaurentSeries.lattice K K (a + (0 : ℕ)) := by
      rw [Nat.cast_zero, add_zero]; exact inf_le_right
    have hsub : Subsingleton
        (↥(W ⊓ TauCeti.LaurentSeries.lattice K K a) ⧸
          (TauCeti.LaurentSeries.lattice K K (a + (0 : ℕ))).comap
            (W ⊓ TauCeti.LaurentSeries.lattice K K a).subtype) :=
      subsingleton_quotient_comap_of_le hle
    refine ⟨inferInstance, ?_⟩
    rw [finrank_quotient_comap_eq_zero_of_le hle, Nat.cast_zero, add_zero, Set.Ico_self,
      Set.inter_empty, Nat.card_of_isEmpty]
  | succ k ih =>
    let W_a := W ⊓ TauCeti.LaurentSeries.lattice K K a
    let W_mid := W ⊓ TauCeti.LaurentSeries.lattice K K (a + k)
    have hstep_eq : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by push_cast; ring
    let U_end := TauCeti.LaurentSeries.lattice K K (a + (k : ℤ) + 1)
    have hle_mid : W_mid ≤ W_a :=
      inf_le_inf_left W (TauCeti.LaurentSeries.lattice_antitone (by omega))
    have hle_end : W ⊓ U_end ≤ W_mid :=
      inf_le_inf_left W (TauCeti.LaurentSeries.lattice_antitone (by omega))
    have heq_top : (W_mid.comap W_a.subtype) =
        (TauCeti.LaurentSeries.lattice K K (a + k)).comap W_a.subtype := by ext x; simp [W_mid, W_a]
    have heq_step : ((W ⊓ U_end).comap W_mid.subtype) = U_end.comap W_mid.subtype := by
      ext x; simp [W_mid]
    have heq_tot : ((W ⊓ U_end).comap W_a.subtype) = U_end.comap W_a.subtype := by ext x; simp [W_a]
    -- Step 1: Identify the step quotient with the range of the `a + k`-th coefficient functional.
    have hstep := finrank_inf_lattice_step W (a + k)
    have hWM_fin : FiniteDimensional K (W_a ⧸ W_mid.comap W_a.subtype) := by
      have hfin_ih := ih.1
      exact LinearEquiv.finiteDimensional (Submodule.quotEquivOfEq _ _ heq_top.symm)
    have hMN_fin : FiniteDimensional K (W_mid ⧸ (W ⊓ U_end).comap W_mid.subtype) := by
      have hfin_step := hstep.1
      exact LinearEquiv.finiteDimensional (Submodule.quotEquivOfEq _ _ heq_step.symm)
    -- Step 2: Apply the Chasles cocycle law along `W ⊓ U_{a+k+1} ≤ W ⊓ U_{a+k} ≤ W ⊓ U_a`.
    have hcomm₁ : IsCommensurable W_a W_mid :=
      isCommensurable_of_le_of_finiteDimensional hle_mid hWM_fin
    have hcomm₂ : IsCommensurable W_mid (W ⊓ U_end) :=
      isCommensurable_of_le_of_finiteDimensional hle_end hMN_fin
    have htot_fin : FiniteDimensional K (W_a ⧸ (W ⊓ U_end).comap W_a.subtype) := by
      have h := (hcomm₁.trans hcomm₂).1
      rwa [inf_eq_right.mpr (le_trans hle_end hle_mid)] at h
    have hadd :
        Module.finrank K (W_a ⧸ (W ⊓ U_end).comap W_a.subtype) =
          Module.finrank K (W_a ⧸ W_mid.comap W_a.subtype) +
            Module.finrank K (W_mid ⧸ (W ⊓ U_end).comap W_mid.subtype) := by
      have hcoc := hcomm₁.relDim_add_relDim hcomm₂
      rw [relDim_def, relDim_def, relDim_def, inf_eq_right.mpr hle_mid, inf_eq_right.mpr hle_end,
        inf_eq_right.mpr (le_trans hle_end hle_mid),
        finrank_quotient_comap_eq_zero_of_le (W₁ := W_mid) le_rfl,
        finrank_quotient_comap_eq_zero_of_le (W₁ := W ⊓ U_end) le_rfl,
        Nat.cast_zero, sub_zero, sub_zero, sub_zero] at hcoc
      exact (Nat.cast_inj (R := ℤ)).mp (by rw [Nat.cast_add]; exact hcoc.symm)
    -- Step 3: Match the step increment with membership of `a + k` in `mayaSet W`.
    rw [hstep_eq]
    refine ⟨LinearEquiv.finiteDimensional (Submodule.quotEquivOfEq _ _ heq_tot), ?_⟩
    rw [← (Submodule.quotEquivOfEq _ _ heq_tot).finrank_eq, hadd,
      (Submodule.quotEquivOfEq _ _ heq_top).finrank_eq,
      (Submodule.quotEquivOfEq _ _ heq_step).finrank_eq, ih.2]
    have hstep_fr : Module.finrank K (W_mid ⧸ U_end.comap W_mid.subtype) =
        if a + (k : ℤ) ∈ mayaSet W then 1 else 0 := hstep.2
    have hins : Finset.Ico a (a + (k : ℤ) + 1) = insert (a + (k : ℤ)) (Finset.Ico a (a + k)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hstep_fr, natCard_inter_Ico_eq_card_filter, natCard_inter_Ico_eq_card_filter, hins,
      Finset.filter_insert]
    have hnotmem : a + (k : ℤ) ∉ (Finset.Ico a (a + k)).filter (· ∈ mayaSet W) := by simp
    split_ifs
    · rw [Finset.card_insert_of_notMem hnotmem]
    · omega

namespace SatoGrassmannian

/-- If $U_b \subseteq W$, then $[b, \infty) \cap \mathbb{Z} \subseteq \mathcal{M}(W)$. -/
theorem Ici_subset_mayaSet (W : SatoGrassmannian K) {b : ℤ}
    (hb : TauCeti.LaurentSeries.lattice K K b ≤ W.toSubmodule) :
    Set.Ici b ⊆ mayaSet W.toSubmodule := fun m hm ↦
  ⟨single m (1 : K), hb (TauCeti.LaurentSeries.single_mem_lattice hm 1),
    single_ne_zero one_ne_zero, order_single one_ne_zero⟩

/-- If $W \subseteq U_a$, then $\mathcal{M}(W)$ is disjoint from $(-\infty, a) \cap \mathbb{Z}$. -/
theorem disjoint_mayaSet_Iio (W : SatoGrassmannian K) {a : ℤ}
    (ha : W.toSubmodule ≤ TauCeti.LaurentSeries.lattice K K a) :
    Disjoint (mayaSet W.toSubmodule) (Set.Iio a) := by
  rw [Set.disjoint_left]; rintro n ⟨w, hwW, hw0, rfl⟩ hlt
  exact coeff_order_eq_zero.not.mpr hw0
    (TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice (ha hwW) hlt)

/-- For every $W \in \mathrm{Gr}(K)$ with $W \subseteq U_a$ and every $b \in \mathbb{Z}$
(in particular when $a \le b$ and $U_b \subseteq W$),
$\dim_K(W / (W \cap U_b)) = \#(\mathcal{M}(W) \cap [a, b))$. -/
theorem finrank_quotient_eq_natCard_mayaSet_Ico (W : SatoGrassmannian K) {a : ℤ} (b : ℤ)
    (ha : W.toSubmodule ≤ TauCeti.LaurentSeries.lattice K K a) :
    Module.finrank K
      (W.toSubmodule ⧸ (TauCeti.LaurentSeries.lattice K K b).comap W.toSubmodule.subtype) =
      Nat.card ↥(mayaSet W.toSubmodule ∩ Set.Ico a b) := by
  rcases lt_or_ge b a with hba | hab
  · have hle : W.toSubmodule ≤ TauCeti.LaurentSeries.lattice K K b :=
      le_trans ha (TauCeti.LaurentSeries.lattice_antitone hba.le)
    rw [finrank_quotient_comap_eq_zero_of_le hle, Set.Ico_eq_empty (not_lt.mpr hba.le),
      Set.inter_empty, Nat.card_of_isEmpty]
  · have hk : a + ((b - a).toNat : ℤ) = b := by omega
    have h := (finrank_inf_lattice_add_nat W.toSubmodule a (b - a).toNat).2
    rw [hk] at h
    let e1 : W.toSubmodule ≃ₗ[K] ↥(W.toSubmodule ⊓ TauCeti.LaurentSeries.lattice K K a) :=
      LinearEquiv.ofEq _ _ (inf_eq_left.mpr ha).symm
    have hmap : Submodule.map e1.toLinearMap
        ((TauCeti.LaurentSeries.lattice K K b).comap W.toSubmodule.subtype) =
        (TauCeti.LaurentSeries.lattice K K b).comap
          (W.toSubmodule ⊓ TauCeti.LaurentSeries.lattice K K a).subtype := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← congrArg Subtype.val hyx],
        fun hx ↦ ⟨⟨x.val, x.property.1⟩, hx, by ext; rfl⟩⟩
    rw [(Submodule.Quotient.equiv _ _ e1 hmap).finrank_eq, h]

/-- For every $W \in \mathrm{Gr}(K)$, the negative Maya set $\mathcal{M}(W) \cap \mathbb{Z}_{< 0}$
is finite. -/
theorem finite_mayaSet_inter_Iio_zero (W : SatoGrassmannian K) :
    (mayaSet W.toSubmodule ∩ Set.Iio (0 : ℤ)).Finite := by
  obtain ⟨a, _, -, -, ha⟩ := W.isSatoSubspace
  refine (Set.finite_Ico a 0).subset fun n ⟨hnM, hn0⟩ ↦ ⟨?_, hn0⟩
  by_contra hna; exact Set.disjoint_left.mp (W.disjoint_mayaSet_Iio ha) hnM (not_le.mp hna)

/-- For every $W \in \mathrm{Gr}(K)$, the nonnegative Maya hole set
$\mathbb{Z}_{\ge 0} \setminus \mathcal{M}(W)$ is finite. -/
theorem finite_Ici_zero_diff_mayaSet (W : SatoGrassmannian K) :
    (Set.Ici (0 : ℤ) \ mayaSet W.toSubmodule).Finite := by
  obtain ⟨_, b, -, hb, -⟩ := W.isSatoSubspace
  refine (Set.finite_Ico 0 (max b 0)).subset fun n ⟨hn0, hnM⟩ ↦ ⟨hn0, ?_⟩
  by_contra hnb
  exact hnM (W.Ici_subset_mayaSet hb (le_trans (le_max_left b 0) (not_lt.mp hnb)))

/-- **Combinatorial Maya index formula**: for every $W \in \mathrm{Gr}(K)$,
$\mathrm{ind}(W) = \#(\mathcal{M}(W) \cap \mathbb{Z}_{< 0}) -
\#(\mathbb{Z}_{\ge 0} \setminus \mathcal{M}(W))$. -/
theorem index_eq_maya_card (W : SatoGrassmannian K) :
    W.index =
      (Nat.card ↥(mayaSet W.toSubmodule ∩ Set.Iio (0 : ℤ)) : ℤ) -
        (Nat.card ↥(Set.Ici (0 : ℤ) \ mayaSet W.toSubmodule) : ℤ) := by
  classical
  -- Step 1: Sandwich `W` inside `U_{b'} ≤ W ≤ U_{a'}` with `a' ≤ 0 ≤ b'`.
  obtain ⟨a, b, -, hb, ha⟩ := W.isSatoSubspace
  let a' := min a 0; let b' := max b 0
  have hb'W : TauCeti.LaurentSeries.lattice K K b' ≤ W.toSubmodule :=
    le_trans (TauCeti.LaurentSeries.lattice_antitone (le_max_left b 0)) hb
  have hWa' : W.toSubmodule ≤ TauCeti.LaurentSeries.lattice K K a' :=
    le_trans ha (TauCeti.LaurentSeries.lattice_antitone (min_le_left a 0))
  rw [index_eq_finrank_quotient_sub W hb'W, finrank_quotient_eq_natCard_mayaSet_Ico W b' hWa']
  -- Step 2: Restrict negative particles and nonnegative holes to finite `Ico` intervals.
  have hneg_eq : mayaSet W.toSubmodule ∩ Set.Iio (0 : ℤ) =
      (((Finset.Ico a' 0).filter (· ∈ mayaSet W.toSubmodule) : Finset ℤ) : Set ℤ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hnM, hn0⟩ ↦ ⟨⟨?_, hn0⟩, hnM⟩, fun ⟨⟨_, hn0⟩, hnM⟩ ↦ ⟨hnM, hn0⟩⟩
    by_contra hlt; exact Set.disjoint_left.mp (W.disjoint_mayaSet_Iio hWa') hnM (not_le.mp hlt)
  have hpos_eq : Set.Ici (0 : ℤ) \ mayaSet W.toSubmodule =
      (((Finset.Ico 0 b').filter (· ∉ mayaSet W.toSubmodule) : Finset ℤ) : Set ℤ) := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_Ici, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hn0, hnM⟩ ↦ ⟨⟨hn0, ?_⟩, hnM⟩, fun ⟨⟨hn0, _⟩, hnM⟩ ↦ ⟨hn0, hnM⟩⟩
    by_contra hge; exact hnM (W.Ici_subset_mayaSet hb'W (not_lt.mp hge))
  rw [hneg_eq, hpos_eq, natCard_inter_Ico_eq_card_filter, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  -- Step 3: Split `[a', b')` at `0` and complement `[0, b')`.
  have hsplit : Finset.Ico a' b' = Finset.Ico a' 0 ∪ Finset.Ico 0 b' := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]
    have ha'0 : a' ≤ 0 := min_le_right a 0
    have hb'0 : 0 ≤ b' := le_max_right b 0
    omega
  have hdisj : Disjoint (Finset.Ico a' 0) (Finset.Ico 0 b') := by
    rw [Finset.disjoint_left]; intro n hn₁ hn₂; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
  have hunion : ((Finset.Ico a' b').filter (· ∈ mayaSet W.toSubmodule)).card =
      ((Finset.Ico a' 0).filter (· ∈ mayaSet W.toSubmodule)).card +
        ((Finset.Ico 0 b').filter (· ∈ mayaSet W.toSubmodule)).card := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.Ico 0 b')
    (· ∈ mayaSet W.toSubmodule)
  rw [Int.card_Ico, sub_zero] at hcompl
  have hb'0 : (b'.toNat : ℤ) = b' := Int.toNat_of_nonneg (le_max_right b 0)
  omega

end SatoGrassmannian

end MayaCombinatorics

section RationalWitnesses

/-- The full space $\mathbb{Q}((X))$ is not commensurable with $U_0(\mathbb{Q})$. -/
theorem not_isCommensurable_top_lattice_zero_rat :
    ¬ IsCommensurable (⊤ : Submodule ℚ ℚ⸨X⸩) (TauCeti.LaurentSeries.lattice ℚ ℚ 0) := by
  intro hcomm
  have hsato : IsSatoSubspace (⊤ : Submodule ℚ ℚ⸨X⸩) :=
    (isSatoSubspace_iff_exists_lattice_le_and_isCommensurable _).mpr ⟨⟨0, le_top⟩, hcomm⟩
  obtain ⟨a, _, -, -, ha⟩ := hsato
  have hmem : single (a - 1) (1 : ℚ) ∈ TauCeti.LaurentSeries.lattice ℚ ℚ a :=
    ha Submodule.mem_top
  have h0 := TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hmem (by omega : a - 1 < a)
  rw [coeff_single_same] at h0; exact one_ne_zero h0

/-- The polar submodule $\mathbb{Q}((X))_-$ is not a Sato subspace (it contains no lattice $U_b$).
-/
theorem not_isSatoSubspace_polarSubmodule_rat :
    ¬ IsSatoSubspace (polarSubmodule ℚ ℚ) := by
  rintro ⟨_, b, -, hb, -⟩
  let m : ℤ := max b 0
  have hm : single m (1 : ℚ) ∈ polarSubmodule ℚ ℚ :=
    hb (TauCeti.LaurentSeries.single_mem_lattice (le_max_left b 0) 1)
  have h0 := mem_polarSubmodule_iff.mp hm m (le_max_right b 0)
  rw [coeff_single_same] at h0; exact one_ne_zero h0

/-- Concrete Sato subspace $W = \mathbb{Q} \cdot X^{-2} \oplus U_1(\mathbb{Q}) \in
\mathrm{Gr}(\mathbb{Q})$ which is not of the form $U_a(\mathbb{Q})$ for any $a \in \mathbb{Z}$. -/
@[expose] noncomputable def ratNonLatticeSatoWitness : SatoGrassmannian ℚ where
  toSubmodule :=
    Submodule.span ℚ {single (-2 : ℤ) (1 : ℚ)} ⊔ TauCeti.LaurentSeries.lattice ℚ ℚ 1
  isSatoSubspace := by
    refine ⟨-2, 1, by omega, le_sup_right, sup_le ?_ ?_⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact TauCeti.LaurentSeries.single_mem_lattice le_rfl 1
    · exact TauCeti.LaurentSeries.lattice_antitone (by omega)

/-- Definitional unfolding of the underlying submodule of `ratNonLatticeSatoWitness`. -/
lemma ratNonLatticeSatoWitness_def :
    ratNonLatticeSatoWitness.toSubmodule =
      Submodule.span ℚ {single (-2 : ℤ) (1 : ℚ)} ⊔ TauCeti.LaurentSeries.lattice ℚ ℚ 1 := rfl

/-- Exact order-profile Maya set of `ratNonLatticeSatoWitness`:
$\mathcal{M}(W) = \{-2\} \cup [1, \infty) \cap \mathbb{Z}$. -/
theorem mayaSet_ratNonLatticeSatoWitness :
    mayaSet ratNonLatticeSatoWitness.toSubmodule = {-2} ∪ Set.Ici (1 : ℤ) := by
  ext n
  simp only [mem_mayaSet_iff, ratNonLatticeSatoWitness_def, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_Ici]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hw0, rfl⟩
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    by_cases hc : c = 0
    · subst hc; rw [zero_smul, zero_add] at hw0 ⊢; right; by_contra hlt
      exact coeff_order_eq_zero.not.mpr hw0
        (TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hv (not_le.mp hlt))
    · left
      have hcoeff_neg2 : (c • single (-2 : ℤ) (1 : ℚ) + v).coeff (-2) ≠ 0 := by
        rw [coeff_add, coeff_smul, coeff_single_same, smul_eq_mul, mul_one,
          TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hv (by omega), add_zero]; exact hc
      apply le_antisymm (order_le_of_coeff_ne_zero hcoeff_neg2); by_contra hlt
      have hlt' : (c • single (-2 : ℤ) (1 : ℚ) + v).order < -2 := not_le.mp hlt
      have hzero : (c • single (-2 : ℤ) (1 : ℚ) + v).coeff
          (c • single (-2 : ℤ) (1 : ℚ) + v).order = 0 := by
        rw [coeff_add, coeff_smul, coeff_single_of_ne hlt'.ne, smul_zero, zero_add,
          TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hv (by omega)]
      exact coeff_order_eq_zero.not.mpr hw0 hzero
  · rintro (rfl | hn1)
    · exact ⟨single (-2 : ℤ) (1 : ℚ), Submodule.mem_sup_left (Submodule.subset_span rfl),
        single_ne_zero one_ne_zero, order_single one_ne_zero⟩
    · exact ⟨single n (1 : ℚ),
        Submodule.mem_sup_right (TauCeti.LaurentSeries.single_mem_lattice hn1 1),
        single_ne_zero one_ne_zero, order_single one_ne_zero⟩

/-- `ratNonLatticeSatoWitness` has Sato virtual dimension $0$ ($1$ pole at $X^{-2}$ balanced by $1$
missing holomorphy order at $X^0$). -/
@[simp, grind =] theorem index_ratNonLatticeSatoWitness : ratNonLatticeSatoWitness.index = 0 := by
  rw [SatoGrassmannian.index_eq_maya_card, mayaSet_ratNonLatticeSatoWitness]
  have hneg : (({-2} ∪ Set.Ici (1 : ℤ)) ∩ Set.Iio (0 : ℤ)) = ({-2} : Set ℤ) := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici,
      Set.mem_Iio]; omega
  have hpos : (Set.Ici (0 : ℤ) \ ({-2} ∪ Set.Ici (1 : ℤ))) = ({0} : Set ℤ) := by
    ext n; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
  rw [hneg, hpos, Nat.card_unique, Nat.card_unique, sub_self]

/-- `ratNonLatticeSatoWitness` is distinct from every pure valuation lattice $U_a(\mathbb{Q})$
(and in particular distinct from `basePoint ℚ`, even though both have index $0$). -/
theorem ratNonLatticeSatoWitness_ne_ofLattice (a : ℤ) :
    ratNonLatticeSatoWitness ≠ SatoGrassmannian.ofLattice ℚ a := by
  intro h
  have hm := congrArg (fun W : SatoGrassmannian ℚ ↦ (-1 : ℤ) ∈ mayaSet W.toSubmodule) h
  have hnot : (-1 : ℤ) ∉ mayaSet ratNonLatticeSatoWitness.toSubmodule := by
    rw [mayaSet_ratNonLatticeSatoWitness]; simp
  have hmem_neg2 : (-2 : ℤ) ∈ mayaSet (SatoGrassmannian.ofLattice ℚ a).toSubmodule := by
    rw [← h, mayaSet_ratNonLatticeSatoWitness]; simp
  have ha_le : a ≤ -2 := by
    by_contra hlt
    exact Set.disjoint_left.mp
      ((SatoGrassmannian.ofLattice ℚ a).disjoint_mayaSet_Iio le_rfl) hmem_neg2 (not_le.mp hlt)
  have hge_neg1 : a ≤ -1 := by omega
  have hmem_neg1 : (-1 : ℤ) ∈ mayaSet (SatoGrassmannian.ofLattice ℚ a).toSubmodule :=
    (SatoGrassmannian.ofLattice ℚ a).Ici_subset_mayaSet le_rfl hge_neg1
  exact hnot (hm.mpr hmem_neg1)

/-- `ratNonLatticeSatoWitness` is a nontrivial index-zero point distinct from `basePoint ℚ`. -/
theorem ratNonLatticeSatoWitness_ne_basePoint :
    ratNonLatticeSatoWitness ≠ SatoGrassmannian.basePoint ℚ :=
  ratNonLatticeSatoWitness_ne_ofLattice 0

end RationalWitnesses

end LaurentSeries
