module

public import PaperLib.RepresentationTheory.Symmetric.GarnirMinGeneration
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison

import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Fulton's Garnir Presentation of Specht Modules

Over any commutative ring $R$, this module constructs the canonical $R[S_n]$-module surjection
$\Psi : M^\mu_R \twoheadrightarrow S^\mu_R$ from the column-tabloid module to the Specht module.
Over any field $k$ of characteristic zero, it identifies $\ker \Psi = G^{\mu,\min}_k = G^\mu_k$,
yielding Fulton's Garnir presentations $M^\mu_k / G^\mu_k \cong S^\mu_k$ and
$M^\mu_k / G^{\mu,\min}_k \cong S^\mu_k$ (along with their partition-indexed counterparts for
$\lambda$), and the complex Young-symmetrizer left-ideal identification over $\mathbb{C}$.

## Main declarations

* `SymmetricGroup.columnTabloidToSpecht`: the canonical $R[S_n]$-module surjection
  $\Psi : M^\mu_R \twoheadrightarrow S^\mu_R$ sending $\bar{t} \mapsto e_t$.
* `SymmetricGroup.ker_columnTabloidToSpecht_eq_garnirMinSubmodule` and
  `SymmetricGroup.ker_columnTabloidToSpecht_eq_garnirSubmodule`: over any field $k$ of
  characteristic zero, $\ker \Psi = G^{\mu,\min}_k = G^\mu_k$.
* `SymmetricGroup.garnirQuotientEquivSpecht`, `SymmetricGroup.garnirMinQuotientEquivSpecht`,
  `SymmetricGroup.garnirQuotientIsoSpechtModule`,
  `SymmetricGroup.garnirMinQuotientIsoSpechtModule`: Fulton's Garnir presentations
  $M^\lambda_k / G^\lambda_k \cong S^\lambda_k$ and $M^\lambda_k / G^{\lambda,\min}_k \cong
  S^\lambda_k$.
* `SymmetricGroup.spechtModuleComplexIsoSpechtModuleℂ`,
  `SymmetricGroup.garnirQuotientℂIsoSpechtModuleℂ`,
  `SymmetricGroup.garnirMinQuotientℂIsoSpechtModuleℂ`,
  `SymmetricGroup.garnirQuotientℂIsoSpechtIdeal`: complex Specht module presentations and
  Young-symmetrizer left-ideal identification.

## References

* Tamar Friedmann, Phil Hanlon, Michelle L. Wachs, *A New Presentation for Specht Modules with
  Distinct Parts*, arXiv:2307.00587 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped BigOperators MonoidAlgebra TensorProduct

namespace SymmetricGroup

open TauCeti

section FultonPresentation

private noncomputable def rawColumnTabloidToSpecht (R : Type*) [CommRing R] (μ : YoungDiagram) :
    (YoungTableau μ →₀ R) →ₗ[R] (spechtSubrepresentation (R := R) μ).toSubmodule :=
  Finsupp.linearCombination R fun t : YoungTableau μ ↦
    (⟨YoungTableau.polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
      (spechtSubrepresentation (R := R) μ).toSubmodule)

private theorem columnRelationSubmodule_le_ker_raw (R : Type*) [CommRing R] (μ : YoungDiagram) :
    columnRelationSubmodule R μ ≤ LinearMap.ker (rawColumnTabloidToSpecht R μ) := by
  rw [columnRelationSubmodule_def, Submodule.span_le]
  rintro _ ⟨t, x, y, hxy, hcol, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, rawColumnTabloidToSpecht,
    Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_zero]
  rw [YoungTableau.polytabloid_relabel_of_mem_colSubgroup
      (YoungTableau.swap_mem_colSubgroup hcol),
    Equiv.Perm.sign_swap hxy, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_smul, add_neg_cancel]

/-- The canonical $R[S_n]$-module homomorphism $\Psi : M^\mu_R \twoheadrightarrow S^\mu_R$ sending
each column tabloid $\bar{t}$ to the polytabloid $e_t$. -/
noncomputable def columnTabloidToSpecht (R : Type*) [CommRing R] (μ : YoungDiagram) :
    (columnTabloidRep R μ).IntertwiningMap
      (spechtSubrepresentation (R := R) μ).toRepresentation where
  toLinearMap := Submodule.liftQ (columnRelationSubmodule R μ)
    (rawColumnTabloidToSpecht R μ) (columnRelationSubmodule_le_ker_raw R μ)
  isIntertwining' σ := by
    apply LinearMap.ext
    intro v
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ v
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g ihf ihg =>
      simp_rw [map_add]
      rw [ihf, ihg]
    | single t r =>
      apply Subtype.ext
      have h1 : (Submodule.mkQ (columnRelationSubmodule R μ)) (Finsupp.single t r) =
          r • columnTabloid R t := by
        have hs : Finsupp.single t r = r • Finsupp.single t (1 : R) := by simp
        rw [hs, map_smul, columnTabloid_def]
        rfl
      have happ : ∀ u : YoungTableau μ,
          (((Submodule.liftQ (columnRelationSubmodule R μ) (rawColumnTabloidToSpecht R μ)
              (columnRelationSubmodule_le_ker_raw R μ)) (columnTabloid R u) :
            (spechtSubrepresentation (R := R) μ).toSubmodule) :
            (permutationModule (R := R) (shapePartition μ)).V) =
            YoungTableau.polytabloid (R := R) u := by
        intro u
        rw [columnTabloid_def, Submodule.liftQ_apply, rawColumnTabloidToSpecht,
          Finsupp.linearCombination_single, one_smul]
      simp only [LinearMap.comp_apply, h1, map_smul, columnTabloidRep_apply_columnTabloid,
        Submodule.coe_smul]
      change r • (((Submodule.liftQ (columnRelationSubmodule R μ) (rawColumnTabloidToSpecht R μ)
            (columnRelationSubmodule_le_ker_raw R μ))
          (columnTabloid R (YoungTableau.relabel σ t)) :
          (spechtSubrepresentation (R := R) μ).toSubmodule) :
          (permutationModule (R := R) (shapePartition μ)).V) =
        r • (((spechtSubrepresentation (R := R) μ).toRepresentation σ)
          ((Submodule.liftQ (columnRelationSubmodule R μ) (rawColumnTabloidToSpecht R μ)
            (columnRelationSubmodule_le_ker_raw R μ)) (columnTabloid R t)) :
          (permutationModule (R := R) (shapePartition μ)).V)
      rw [happ]
      change r • YoungTableau.polytabloid (R := R) (YoungTableau.relabel σ t) =
        r • (permutationModule (R := R) (shapePartition μ)).ρ σ
          (((Submodule.liftQ (columnRelationSubmodule R μ) (rawColumnTabloidToSpecht R μ)
              (columnRelationSubmodule_le_ker_raw R μ)) (columnTabloid R t) :
            (spechtSubrepresentation (R := R) μ).toSubmodule) :
            (permutationModule (R := R) (shapePartition μ)).V)
      rw [happ, YoungTableau.polytabloid_relabel]

/-- Evaluating `columnTabloidToSpecht` on `columnTabloid R t` yields the polytabloid `e_t`. -/
@[simp]
theorem columnTabloidToSpecht_apply (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    columnTabloidToSpecht R μ (columnTabloid R t) =
      ⟨YoungTableau.polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ := by
  apply Subtype.ext
  change (((Submodule.liftQ (columnRelationSubmodule R μ) (rawColumnTabloidToSpecht R μ)
      (columnRelationSubmodule_le_ker_raw R μ)) (columnTabloid R t) :
      (spechtSubrepresentation (R := R) μ).toSubmodule) :
      (permutationModule (R := R) (shapePartition μ)).V) =
    YoungTableau.polytabloid (R := R) t
  rw [columnTabloid_def, Submodule.liftQ_apply, rawColumnTabloidToSpecht,
    Finsupp.linearCombination_single, one_smul]

/-- `columnTabloidToSpecht R μ` is surjective onto the Specht module $S^\mu_R$. -/
theorem columnTabloidToSpecht_surjective (R : Type*) [CommRing R] (μ : YoungDiagram) :
    Function.Surjective (columnTabloidToSpecht R μ) := by
  intro ⟨w, hw⟩
  rw [spechtSubrepresentation_toSubmodule] at hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, rfl⟩ := hy
    exact ⟨columnTabloid R t, columnTabloidToSpecht_apply R t⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨vx, hvx⟩ := ihx (by rwa [spechtSubrepresentation_toSubmodule])
    obtain ⟨vy, hvy⟩ := ihy (by rwa [spechtSubrepresentation_toSubmodule])
    exact ⟨vx + vy, by rw [map_add, hvx, hvy]; rfl⟩
  | smul r x hx ihx =>
    obtain ⟨vx, hvx⟩ := ihx (by rwa [spechtSubrepresentation_toSubmodule])
    exact ⟨r • vx, by rw [map_smul, hvx]; rfl⟩

private theorem asAlgebraHom_antisymmetrizerOn_garnirSet_polytabloid_eq_zero_of_charZero
    (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram} (t : YoungTableau μ) {i j : ℕ}
    (h : (i, j + 1) ∈ μ) :
    (permutationModule (R := k) (shapePartition μ)).ρ.asAlgebraHom
        (antisymmetrizerOn k (YoungTableau.garnirSet t i j))
        (YoungTableau.polytabloid (R := k) t) = 0 := by
  rw [YoungTableau.polytabloid_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [map_smul]
  obtain ⟨x, hx, y, hy, hxy, hrow⟩ := YoungTableau.exists_ne_rowIndex_relabel_eq t
    (fun _ hk ↦ YoungTableau.colLen_colIndex_le_colLen_of_mem_garnirSet hk)
    (by rw [YoungTableau.card_garnirSet t h]; exact Nat.lt_succ_self _) q.property
  have h2 : Function.Injective
      (fun w : (permutationModule (R := k) (shapePartition μ)).V ↦ (2 : ℕ) • w) := by
    intro w₁ w₂ hw
    dsimp only at hw
    rw [two_nsmul, two_nsmul, ← two_smul k w₁, ← two_smul k w₂] at hw
    exact smul_right_injective _ (by norm_num : (2 : k) ≠ 0) hw
  have hzero : (permutationModule (R := k) (shapePartition μ)).ρ.asAlgebraHom
      (antisymmetrizerOn k (YoungTableau.garnirSet t i j))
      (MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • YoungTableau.tabloid t) (1 : k)) =
      0 := by
    refine asAlgebraHom_antisymmetrizerOn_apply_eq_zero h2 _
      (fun w hw ↦ Equiv.swap_apply_of_ne_of_ne (fun h1 ↦ hw (h1 ▸ hx)) (fun h1 ↦ hw (h1 ▸ hy)))
      (Equiv.Perm.sign_swap hxy) ?_
    rw [Representation.ofMulAction_single, ← YoungTableau.tabloid_relabel]
    exact congrArg (MonoidAlgebra.single · (1 : k))
      (YoungTableau.smul_tabloid_eq_self_iff.mpr (YoungTableau.swap_mem_rowSubgroup hrow))
  rw [hzero, smul_zero]

/-- Over any field `k` of characteristic zero, the minimal Garnir submodule lies in the kernel of
`columnTabloidToSpecht k μ`. -/
theorem garnirMinSubmodule_le_ker_columnTabloidToSpecht (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    garnirMinSubmodule k μ ≤ LinearMap.ker (columnTabloidToSpecht k μ).toLinearMap := by
  rw [garnirMinSubmodule_def]
  refine iSup_le fun c ↦ ?_
  rw [garnirMinColSubmodule_def, Submodule.span_le]
  rintro _ ⟨t, hc, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  have h0 : (0, c + 1) ∈ μ :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  have hA := asAlgebraHom_antisymmetrizerOn_garnirSet_zero_columnTabloid k t h0
  have hmapA : columnTabloidToSpecht k μ ((columnTabloidRep k μ).asAlgebraHom
      (antisymmetrizerOn k (YoungTableau.garnirSet t 0 c)) (columnTabloid k t)) = 0 := by
    rw [antisymmetrizerOn_def, asAlgebraHom_subgroupCharSum_apply, map_sum]
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    have hback := asAlgebraHom_antisymmetrizerOn_garnirSet_polytabloid_eq_zero_of_charZero k t h0
    rw [antisymmetrizerOn_def, asAlgebraHom_subgroupCharSum_apply] at hback
    rw [← hback]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, Submodule.coe_smul]
    congr 1
    have hint := LinearMap.congr_fun ((columnTabloidToSpecht k μ).isIntertwining' σ)
      (columnTabloid k t)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hint
    have hval := congrArg Subtype.val hint
    change ((columnTabloidToSpecht k μ (columnTabloidRep k μ σ (columnTabloid k t)) :
        (spechtSubrepresentation (R := k) μ).toSubmodule) :
        (permutationModule (R := k) (shapePartition μ)).V) =
      (permutationModule (R := k) (shapePartition μ)).ρ σ
        ((columnTabloidToSpecht k μ (columnTabloid k t) :
          (spechtSubrepresentation (R := k) μ).toSubmodule) :
          (permutationModule (R := k) (shapePartition μ)).V) at hval
    rw [columnTabloidToSpecht_apply] at hval
    exact hval
  rw [hA, map_smul] at hmapA
  have hne : ((μ.colLen c).factorial : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (smul_eq_zero.mp hmapA).resolve_left hne

private theorem colLen_le_card (μ : YoungDiagram) (c : ℕ) : μ.colLen c ≤ μ.card := by
  rw [μ.colLen_eq_card]
  exact Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).1

private theorem rowLen_le_card (μ : YoungDiagram) (r : ℕ) : μ.rowLen r ≤ μ.card := by
  rw [μ.rowLen_eq_card]
  exact Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).1

private def tableauWeight {μ : YoungDiagram} (t : YoungTableau μ) : ℕ :=
  (μ.card ^ 3 + 1) * ∑ m : Fin μ.card, YoungTableau.colIndex t m * (m : ℕ) +
    ∑ m : Fin μ.card, YoungTableau.rowIndex t m * (m : ℕ)

private theorem sum_rowIndex_mul_le {μ : YoungDiagram} (t : YoungTableau μ) :
    ∑ m : Fin μ.card, YoungTableau.rowIndex t m * (m : ℕ) ≤ μ.card ^ 3 := by
  calc ∑ m : Fin μ.card, YoungTableau.rowIndex t m * (m : ℕ)
      ≤ ∑ _ : Fin μ.card, μ.card * μ.card := by
        refine Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul ?_ m.isLt.le
        have hmem : (YoungTableau.rowIndex t m, YoungTableau.colIndex t m) ∈ μ :=
          YoungTableau.rowIndex_colIndex_mem t m
        exact (YoungDiagram.mem_iff_lt_colLen.mp hmem).le.trans
          (colLen_le_card μ (YoungTableau.colIndex t m))
    _ = μ.card ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

private theorem tableauWeight_le {μ : YoungDiagram} (t : YoungTableau μ) :
    tableauWeight t ≤ (μ.card ^ 3 + 1) * μ.card ^ 3 + μ.card ^ 3 := by
  have hcol_sum : ∑ m : Fin μ.card, YoungTableau.colIndex t m * (m : ℕ) ≤ μ.card ^ 3 := by
    calc ∑ m : Fin μ.card, YoungTableau.colIndex t m * (m : ℕ)
        ≤ ∑ _ : Fin μ.card, μ.card * μ.card := by
          refine Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul ?_ m.isLt.le
          have hmem : (YoungTableau.rowIndex t m, YoungTableau.colIndex t m) ∈ μ :=
            YoungTableau.rowIndex_colIndex_mem t m
          exact (YoungDiagram.mem_iff_lt_rowLen.mp hmem).le.trans
            (rowLen_le_card μ (YoungTableau.rowIndex t m))
      _ = μ.card ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hcol_sum) (sum_rowIndex_mul_le t)

private theorem quotient_garnirMin_eq_span_standard (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    Submodule.span k (Set.range fun T : StandardYoungTableau μ ↦
        Submodule.Quotient.mk (p := garnirMinSubmodule k μ) (columnTabloid k T.toTableau)) = ⊤ := by
  rw [eq_top_iff]
  suffices h : ∀ f : YoungTableau μ →₀ k,
      Submodule.mkQ (garnirMinSubmodule k μ)
        (Submodule.mkQ (columnRelationSubmodule k μ) f) ∈
        Submodule.span k (Set.range fun T : StandardYoungTableau μ ↦
          Submodule.Quotient.mk (p := garnirMinSubmodule k μ) (columnTabloid k T.toTableau)) by
    intro q _
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ v
    exact h f
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ iha ihb
  | single t r =>
    have h1 : Submodule.mkQ (garnirMinSubmodule k μ)
        (Submodule.mkQ (columnRelationSubmodule k μ) (Finsupp.single t r)) =
        r • Submodule.mkQ (garnirMinSubmodule k μ) (columnTabloid k t) := by
      have hs : Finsupp.single t r = r • Finsupp.single t (1 : k) := by simp
      rw [hs, map_smul, map_smul, columnTabloid_def]
      rfl
    rw [h1]
    refine Submodule.smul_mem _ r ?_
    let B := (μ.card ^ 3 + 1) * μ.card ^ 3 + μ.card ^ 3
    suffices h : ∀ d : ℕ, ∀ t : YoungTableau μ, B - tableauWeight t = d →
        Submodule.mkQ (garnirMinSubmodule k μ) (columnTabloid k t) ∈
          Submodule.span k (Set.range fun T : StandardYoungTableau μ ↦
            Submodule.Quotient.mk (p := garnirMinSubmodule k μ) (columnTabloid k T.toTableau)) from
      h (B - tableauWeight t) t rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t hd
      by_cases hcs : t.IsColumnStrict
      · by_cases hrs : ∀ {i j₁ j₂ : ℕ} (hij : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
            t ⟨(i, j₁), μ.up_left_mem le_rfl hij.le hcell⟩ < t ⟨(i, j₂), hcell⟩
        · let T : StandardYoungTableau μ :=
            { toTableau := t
              row_strict' := fun hij hcell ↦ hrs hij hcell
              col_strict' := fun hij hcell ↦
                (YoungTableau.isColumnStrict_iff.mp hcs) _ _ rfl hij }
          exact Submodule.subset_span ⟨T, rfl⟩
        · push Not at hrs
          obtain ⟨i, j₁, j₂, hij, hcell, hle⟩ := hrs
          have hex_adj : ∃ c : ℕ, ∃ (hc1 : (i, c + 1) ∈ μ),
              t ⟨(i, c + 1), hc1⟩ < t ⟨(i, c), μ.up_left_mem le_rfl (Nat.le_succ c) hc1⟩ := by
            have hstep : ∀ gap : ℕ, ∀ c₁ c₂ : ℕ, c₂ - c₁ = gap → ∀ (hlt : c₁ < c₂),
                ∀ (hc2 : (i, c₂) ∈ μ),
                t ⟨(i, c₂), hc2⟩ ≤ t ⟨(i, c₁), μ.up_left_mem le_rfl hlt.le hc2⟩ →
                ∃ c : ℕ, ∃ (hc1 : (i, c + 1) ∈ μ),
                  t ⟨(i, c + 1), hc1⟩ < t ⟨(i, c), μ.up_left_mem le_rfl (Nat.le_succ c) hc1⟩ := by
              intro gap
              induction gap with
              | zero => intro c₁ c₂ hgap hlt; omega
              | succ m ihg =>
                intro c₁ c₂ hgap hlt hc2 hle'
                have hc1_succ : (i, c₁ + 1) ∈ μ := μ.up_left_mem le_rfl hlt hc2
                have hc1_mem : (i, c₁) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ c₁) hc1_succ
                by_cases h1 : t ⟨(i, c₁ + 1), hc1_succ⟩ < t ⟨(i, c₁), hc1_mem⟩
                · exact ⟨c₁, hc1_succ, h1⟩
                · have hge : t ⟨(i, c₁), hc1_mem⟩ < t ⟨(i, c₁ + 1), hc1_succ⟩ := by
                    have hne : t ⟨(i, c₁), hc1_mem⟩ ≠ t ⟨(i, c₁ + 1), hc1_succ⟩ :=
                      t.injective.ne fun h ↦ by
                        have := congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h
                        dsimp only at this
                        omega
                    exact lt_of_le_of_ne (not_lt.mp h1) hne
                  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
                  · subst heq; exact absurd (hge.trans_le hle') (lt_irrefl _)
                  · exact ihg (c₁ + 1) c₂ (by omega) hlt' hc2 (hle'.trans hge.le)
            exact hstep (j₂ - j₁) j₁ j₂ rfl hij hcell hle
          obtain ⟨c, hc1, hlt_adj⟩ := hex_adj
          set X := YoungTableau.garnirSet t i c
          have hA_mem : (columnTabloidRep k μ).asAlgebraHom
              (antisymmetrizerOn k X) (columnTabloid k t) ∈ garnirMinSubmodule k μ := by
            rw [garnirMinSubmodule_def]
            exact le_iSup (garnirMinColSubmodule k μ) c
              (YoungTableau.asAlgebraHom_antisymmetrizerOn_garnirSet_columnTabloid_mem k t hc1)
          have hA_zero : Submodule.mkQ (garnirMinSubmodule k μ)
              ((columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X) (columnTabloid k t)) =
              0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact hA_mem
          rw [antisymmetrizerOn_def, asAlgebraHom_subgroupCharSum_apply, map_sum] at hA_zero
          classical
          let HX := fixingSubgroup (Equiv.Perm (Fin μ.card)) ((X : Set (Fin μ.card))ᶜ)
          let _ : Fintype ↥HX := Fintype.ofFinite _
          have hA_zero' : (∑ σ : ↥HX, Submodule.mkQ (garnirMinSubmodule k μ)
                (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                  columnTabloidRep k μ σ.val (columnTabloid k t))) = 0 := by
            convert hA_zero
          have hsplit : (∑ σ : ↥HX, Submodule.mkQ (garnirMinSubmodule k μ)
                (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                  columnTabloidRep k μ σ.val (columnTabloid k t))) =
              (∑ σ ∈ (Finset.univ : Finset ↥HX).filter
                  (fun σ : ↥HX ↦ σ.val ∈ YoungTableau.colSubgroup t),
                Submodule.mkQ (garnirMinSubmodule k μ)
                  (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                    columnTabloidRep k μ σ.val (columnTabloid k t))) +
              (∑ σ ∈ (Finset.univ : Finset ↥HX).filter
                  (fun σ : ↥HX ↦ σ.val ∉ YoungTableau.colSubgroup t),
                Submodule.mkQ (garnirMinSubmodule k μ)
                  (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                    columnTabloidRep k μ σ.val (columnTabloid k t))) :=
            (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ↥HX)
              (fun σ : ↥HX ↦ σ.val ∈ YoungTableau.colSubgroup t)
              (fun σ : ↥HX ↦ Submodule.mkQ (garnirMinSubmodule k μ)
                (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                  columnTabloidRep k μ σ.val (columnTabloid k t)))).symm
          rw [hsplit] at hA_zero'
          have hcol_part : (∑ σ ∈ (Finset.univ : Finset ↥HX).filter
              (fun σ : ↥HX ↦ σ.val ∈ YoungTableau.colSubgroup t),
              Submodule.mkQ (garnirMinSubmodule k μ)
                (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                  columnTabloidRep k μ σ.val (columnTabloid k t))) =
              (((Finset.univ : Finset ↥HX).filter
                (fun σ : ↥HX ↦ σ.val ∈ YoungTableau.colSubgroup t)).card : k) •
                Submodule.mkQ (garnirMinSubmodule k μ) (columnTabloid k t) := by
            have hterm : ∀ σ ∈ (Finset.univ : Finset ↥HX).filter
                (fun σ : ↥HX ↦ σ.val ∈ YoungTableau.colSubgroup t),
                Submodule.mkQ (garnirMinSubmodule k μ)
                  (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                    columnTabloidRep k μ σ.val (columnTabloid k t)) =
                Submodule.mkQ (garnirMinSubmodule k μ) (columnTabloid k t) := by
              intro σ hσ
              rw [columnTabloidRep_apply_columnTabloid,
                columnTabloid_relabel_of_mem_colSubgroup k (Finset.mem_filter.mp hσ).2]
              simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
                coe_signLinearCharacter_apply, smul_smul, ← Int.cast_mul, ← Units.val_mul,
                Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k]
          rw [hcol_part] at hA_zero'
          have hN_pos : 0 < ((Finset.univ : Finset ↥HX).filter
              (fun σ : ↥HX ↦ σ.val ∈ YoungTableau.colSubgroup t)).card :=
            Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem _⟩⟩
          have hN_ne : (((Finset.univ : Finset ↥HX).filter
              (fun σ : ↥HX ↦ σ.val ∈ YoungTableau.colSubgroup t)).card : k) ≠
              0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
          have hnoncol_mem : (∑ σ ∈ (Finset.univ : Finset ↥HX).filter
              (fun σ : ↥HX ↦ σ.val ∉ YoungTableau.colSubgroup t),
              Submodule.mkQ (garnirMinSubmodule k μ)
                (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                  columnTabloidRep k μ σ.val (columnTabloid k t))) ∈
              Submodule.span k (Set.range fun T : StandardYoungTableau μ ↦
                Submodule.Quotient.mk (p := garnirMinSubmodule k μ)
                  (columnTabloid k T.toTableau)) := by
            refine Submodule.sum_mem _ fun σ hσ ↦ ?_
            rw [map_smul, columnTabloidRep_apply_columnTabloid]
            refine Submodule.smul_mem _ _ (ih (B - tableauWeight (YoungTableau.relabel σ.val t)) ?_
              (YoungTableau.relabel σ.val t) rfl)
            have hw_lt : tableauWeight t < tableauWeight (YoungTableau.relabel σ.val t) := by
              have hsupp : ∀ w ∉ X, σ.val w = w := fun w hw ↦
                (mem_fixingSubgroup_iff _).mp σ.property w (by simpa using hw)
              have hnot_col : σ.val ∉ YoungTableau.colSubgroup t := (Finset.mem_filter.mp hσ).2
              have hnot_img : (YoungTableau.garnirSetLeft t i c).image σ.val ≠
                  YoungTableau.garnirSetLeft t i c := fun himg ↦
                hnot_col ((YoungTableau.mem_colSubgroup_iff_image_garnirSetLeft_eq hsupp).mpr himg)
              set XL := YoungTableau.garnirSetLeft t i c
              let XR : Finset (Fin μ.card) :=
                {k | YoungTableau.colIndex t k = c + 1 ∧ YoungTableau.rowIndex t k ≤ i}
              have hX_disj : Disjoint XL XR := by
                rw [Finset.disjoint_left]
                intro k hL hR
                simp only [XL, XR, YoungTableau.mem_garnirSetLeft, Finset.mem_filter] at hL hR
                omega
              have hX_union : XL ∪ XR = X := by
                ext k
                simp [X, XL, XR, YoungTableau.mem_garnirSet, YoungTableau.mem_garnirSetLeft]
              have h_ap_inv : ∀ a, σ.val (σ.val⁻¹ a) = a := fun a ↦ by simp
              have h_inv_ap : ∀ a, σ.val⁻¹ (σ.val a) = a := fun a ↦ by simp
              have h_img_X : ∀ z ∈ X, σ.val z ∈ X := by
                intro z hz
                by_contra hnot
                have heq : σ.val z = z := σ.val.injective (hsupp (σ.val z) hnot)
                exact hnot (heq.symm ▸ hz)
              have h_pre_X : ∀ z ∈ X, σ.val⁻¹ z ∈ X := by
                intro z hz
                by_contra hnot
                have hfix : σ.val (σ.val⁻¹ z) = σ.val⁻¹ z := hsupp (σ.val⁻¹ z) hnot
                rw [h_ap_inv] at hfix
                exact hnot (hfix ▸ hz)
              have hcol_out : ∀ m ∉ X,
                  YoungTableau.colIndex (YoungTableau.relabel σ.val t) m =
                    YoungTableau.colIndex t m := fun m hm ↦ by
                rw [YoungTableau.colIndex_relabel]
                have hinv : σ.val⁻¹ m = m :=
                  σ.val.injective (by rw [h_ap_inv, hsupp m hm])
                rw [hinv]
              have hcol_in : ∀ m ∈ X,
                  YoungTableau.colIndex (YoungTableau.relabel σ.val t) m =
                    c + if m ∈ XR.image σ.val then 1 else 0 := by
                intro m hm
                rw [YoungTableau.colIndex_relabel]
                have hinvX := h_pre_X m hm
                rw [← hX_union, Finset.mem_union] at hinvX
                by_cases hmR : m ∈ XR.image σ.val
                · obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hmR
                  simp [h_inv_ap, hmR, (Finset.mem_filter.mp hzR).2.1]
                · simp only [hmR, ↓reduceIte, add_zero]
                  rcases hinvX with hL | hR
                  · exact (YoungTableau.mem_garnirSetLeft.mp hL).1
                  · exact absurd
                      (Finset.mem_image.mpr ⟨σ.val⁻¹ m, hR, h_ap_inv _⟩) hmR
              have hcol_t_in : ∀ m ∈ X,
                  YoungTableau.colIndex t m = c + if m ∈ XR then 1 else 0 := by
                intro m hm
                rw [← hX_union, Finset.mem_union] at hm
                by_cases hmR : m ∈ XR
                · simp [hmR, (Finset.mem_filter.mp hmR).2.1]
                · simp only [hmR, ↓reduceIte, add_zero]
                  rcases hm with hL | hR
                  · exact (YoungTableau.mem_garnirSetLeft.mp hL).1
                  · exact absurd hR hmR
              have hsum_col_diff :
                  ∑ m ∈ X, YoungTableau.colIndex (YoungTableau.relabel σ.val t) m * (m : ℕ) =
                    (∑ m ∈ X, YoungTableau.colIndex t m * (m : ℕ)) +
                    (∑ m ∈ XR.image σ.val, (m : ℕ)) - (∑ m ∈ XR, (m : ℕ)) := by
                have h1 : ∑ m ∈ X, YoungTableau.colIndex (YoungTableau.relabel σ.val t) m *
                    (m : ℕ) =
                    c * (∑ m ∈ X, (m : ℕ)) + ∑ m ∈ XR.image σ.val, (m : ℕ) := by
                  have hsubR : XR.image σ.val ⊆ X := fun z hz ↦ by
                    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
                    exact h_img_X w (hX_union ▸ Finset.mem_union_right _ hw)
                  calc ∑ m ∈ X,
                        YoungTableau.colIndex (YoungTableau.relabel σ.val t) m * (m : ℕ)
                      = ∑ m ∈ X, (c * (m : ℕ) +
                          if m ∈ XR.image σ.val then (m : ℕ) else 0) := by
                        refine Finset.sum_congr rfl fun m hm ↦ ?_
                        rw [hcol_in m hm, add_mul]
                        split_ifs <;> simp
                    _ = c * (∑ m ∈ X, (m : ℕ)) + ∑ m ∈ XR.image σ.val, (m : ℕ) := by
                        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
                          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubR]
                have h2 : ∑ m ∈ X, YoungTableau.colIndex t m * (m : ℕ) =
                    c * (∑ m ∈ X, (m : ℕ)) + ∑ m ∈ XR, (m : ℕ) := by
                  have hsubR : XR ⊆ X := hX_union ▸ Finset.subset_union_right
                  calc ∑ m ∈ X, YoungTableau.colIndex t m * (m : ℕ)
                      = ∑ m ∈ X, (c * (m : ℕ) + if m ∈ XR then (m : ℕ) else 0) := by
                        refine Finset.sum_congr rfl fun m hm ↦ ?_
                        rw [hcol_t_in m hm, add_mul]
                        split_ifs <;> simp
                    _ = c * (∑ m ∈ X, (m : ℕ)) + ∑ m ∈ XR, (m : ℕ) := by
                        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
                          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubR]
                omega
              let A := XL \ XL.image σ.val
              let B_set := XR \ XR.image σ.val
              have hA_nonempty : A.Nonempty := by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
                exact hnot_img (Finset.eq_of_subset_of_card_le hemp
                  (Finset.card_image_of_injective _ σ.val.injective).le).symm
              have himg_union : XL.image σ.val ∪ XR.image σ.val = X := by
                rw [← Finset.image_union, hX_union]
                ext z
                refine ⟨fun hz ↦ by
                    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
                    exact h_img_X w hw,
                  fun hz ↦ Finset.mem_image.mpr ⟨σ.val⁻¹ z, h_pre_X z hz, h_ap_inv _⟩⟩
              have himg_disj : Disjoint (XL.image σ.val) (XR.image σ.val) := by
                rw [Finset.disjoint_left]
                intro z h1 h2
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
                cases σ.val.injective hab
                exact Finset.disjoint_left.mp hX_disj ha hb
              have hXR_img_split : XR.image σ.val = A ∪ (XR ∩ XR.image σ.val) := by
                ext z
                simp only [A, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
                constructor
                · intro hz
                  have hzX : z ∈ X := himg_union ▸ Finset.mem_union_right _ hz
                  rw [← hX_union, Finset.mem_union] at hzX
                  rcases hzX with hzL | hzR
                  · left
                    exact ⟨hzL, fun hzL_img ↦ Finset.disjoint_left.mp himg_disj hzL_img hz⟩
                  · right
                    exact ⟨hzR, hz⟩
                · rintro (⟨hzL, hznotL⟩ | ⟨_, hz⟩)
                  · have hzX : z ∈ X := hX_union ▸ Finset.mem_union_left _ hzL
                    rw [← himg_union, Finset.mem_union] at hzX
                    exact hzX.resolve_left hznotL
                  · exact hz
              have hXR_split : XR = B_set ∪ (XR ∩ XR.image σ.val) := by
                ext z
                simp only [B_set, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
                tauto
              have hcard_AB : A.card = B_set.card := by
                have h1 : XR.card = A.card + (XR ∩ XR.image σ.val).card := by
                  have hc := congrArg Finset.card hXR_img_split
                  rw [Finset.card_image_of_injective _ σ.val.injective,
                    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 ↦
                      Finset.disjoint_left.mp hX_disj (Finset.mem_sdiff.mp h1).1
                        (Finset.mem_inter.mp h2).1)] at hc
                  exact hc
                have h2 : XR.card = B_set.card + (XR ∩ XR.image σ.val).card := by
                  have hc := congrArg Finset.card hXR_split
                  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 ↦
                    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)] at hc
                  exact hc
                omega
              have hlt_AB : ∀ a ∈ A, ∀ b ∈ B_set, (b : ℕ) < (a : ℕ) := by
                intro a ha b hb
                have haL := YoungTableau.mem_garnirSetLeft.mp (Finset.mem_sdiff.mp ha).1
                have hbR := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
                have ha_ge : t ⟨(i, c), μ.up_left_mem le_rfl (Nat.le_succ c) hc1⟩ ≤ a := by
                  let cellA : ↥μ.cells := ⟨(YoungTableau.rowIndex t a, c),
                    haL.1 ▸ YoungTableau.rowIndex_colIndex_mem t a⟩
                  have ha_eq : a = t cellA := by
                    have hcell : cellA = t.symm a := Subtype.ext (Prod.ext
                      (YoungTableau.rowIndex_def t a)
                      (haL.1.symm.trans (YoungTableau.colIndex_def t a)))
                    simp [hcell]
                  rw [ha_eq]
                  rcases Nat.eq_or_lt_of_le haL.2 with hreq | hrlt
                  · subst hreq; exact le_rfl
                  · exact ((YoungTableau.isColumnStrict_iff.mp hcs)
                      ⟨(i, c), μ.up_left_mem le_rfl (Nat.le_succ c) hc1⟩ cellA rfl hrlt).le
                have hb_le : b ≤ t ⟨(i, c + 1), hc1⟩ := by
                  let cellB : ↥μ.cells := ⟨(YoungTableau.rowIndex t b, c + 1),
                    hbR.1 ▸ YoungTableau.rowIndex_colIndex_mem t b⟩
                  have hb_eq : b = t cellB := by
                    have hcell : cellB = t.symm b := Subtype.ext (Prod.ext
                      (YoungTableau.rowIndex_def t b)
                      (hbR.1.symm.trans (YoungTableau.colIndex_def t b)))
                    simp [hcell]
                  rw [hb_eq]
                  rcases Nat.eq_or_lt_of_le hbR.2 with hreq | hrlt
                  · subst hreq; exact le_rfl
                  · exact ((YoungTableau.isColumnStrict_iff.mp hcs)
                      cellB ⟨(i, c + 1), hc1⟩ rfl hrlt).le
                exact hb_le.trans_lt (hlt_adj.trans_le ha_ge)
              have hsum_AB : (∑ b ∈ B_set, (b : ℕ)) + 1 ≤ ∑ a ∈ A, (a : ℕ) := by
                have hB_pos : 1 ≤ B_set.card := hcard_AB ▸ Finset.card_pos.mpr hA_nonempty
                let eAB : ↥B_set ≃ ↥A :=
                  (B_set.equivFin.trans (finCongr hcard_AB.symm)).trans A.equivFin.symm
                rw [← Finset.sum_coe_sort B_set, ← Finset.sum_coe_sort A]
                have hsumA_eq' : ∑ a : ↥A, (a.val : ℕ) = ∑ b : ↥B_set, ((eAB b).val : ℕ) :=
                  (Fintype.sum_equiv eAB _ _ fun _ ↦ rfl).symm
                rw [hsumA_eq']
                have hle_sum : ∑ b : ↥B_set, ((b.val : ℕ) + 1) ≤ ∑ b : ↥B_set, ((eAB b).val : ℕ) :=
                  Finset.sum_le_sum fun b _ ↦ Nat.succ_le_of_lt (hlt_AB (eAB b).val
                      (eAB b).property b.val b.property)
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_coe, smul_eq_mul, mul_one] at hle_sum
                omega
              have hcolX_lt : (∑ m ∈ X, YoungTableau.colIndex t m * (m : ℕ)) + 1 ≤
                  ∑ m ∈ X, YoungTableau.colIndex (YoungTableau.relabel σ.val t) m * (m : ℕ) := by
                have hR_img : ∑ m ∈ XR.image σ.val, (m : ℕ) =
                    (∑ a ∈ A, (a : ℕ)) + ∑ z ∈ XR ∩ XR.image σ.val, (z : ℕ) := by
                  conv_lhs =>
                    rw [hXR_img_split, Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦
                      Finset.disjoint_left.mp hX_disj (Finset.mem_sdiff.mp h1).1
                        (Finset.mem_inter.mp h2).1)]
                have hR_orig : ∑ m ∈ XR, (m : ℕ) =
                    (∑ b ∈ B_set, (b : ℕ)) + ∑ z ∈ XR ∩ XR.image σ.val, (z : ℕ) := by
                  conv_lhs =>
                    rw [hXR_split, Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦
                      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
                omega
              have hcol_all_lt : (∑ m : Fin μ.card, YoungTableau.colIndex t m * (m : ℕ)) + 1 ≤
                  ∑ m : Fin μ.card,
                    YoungTableau.colIndex (YoungTableau.relabel σ.val t) m * (m : ℕ) := by
                rw [← Finset.sum_sdiff (Finset.subset_univ X),
                  ← Finset.sum_sdiff (Finset.subset_univ X)]
                have hout : ∑ m ∈ Finset.univ \ X,
                    YoungTableau.colIndex (YoungTableau.relabel σ.val t) m * (m : ℕ) =
                    ∑ m ∈ Finset.univ \ X, YoungTableau.colIndex t m * (m : ℕ) :=
                  Finset.sum_congr rfl fun m hm ↦ by
                    rw [hcol_out m (Finset.mem_sdiff.mp hm).2]
                rw [hout]
                omega
              have hrow_t_le := sum_rowIndex_mul_le t
              unfold tableauWeight
              have hmul := Nat.mul_le_mul_left (μ.card ^ 3 + 1) hcol_all_lt
              rw [Nat.mul_add, Nat.mul_one] at hmul
              omega
            have htot_le := tableauWeight_le (YoungTableau.relabel σ.val t)
            omega
          have hsolve : Submodule.mkQ (garnirMinSubmodule k μ) (columnTabloid k t) =
              - (((Finset.univ : Finset ↥HX).filter (fun σ : ↥HX ↦
                  σ.val ∈ YoungTableau.colSubgroup t)).card : k)⁻¹ •
                (∑ σ ∈ (Finset.univ : Finset ↥HX).filter (fun σ : ↥HX ↦
                    σ.val ∉ YoungTableau.colSubgroup t),
                  Submodule.mkQ (garnirMinSubmodule k μ)
                    (((Units.coeHom k).comp (signLinearCharacter k (Fin μ.card))) σ.val •
                      columnTabloidRep k μ σ.val (columnTabloid k t))) := by
            have h1 := eq_neg_of_add_eq_zero_left hA_zero'
            calc Submodule.mkQ (garnirMinSubmodule k μ) (columnTabloid k t)
                = (((Finset.univ : Finset ↥HX).filter (fun σ : ↥HX ↦
                    σ.val ∈ YoungTableau.colSubgroup t)).card : k)⁻¹ •
                    ((((Finset.univ : Finset ↥HX).filter (fun σ : ↥HX ↦
                      σ.val ∈ YoungTableau.colSubgroup t)).card : k) •
                      Submodule.mkQ (garnirMinSubmodule k μ) (columnTabloid k t)) := by
                  rw [smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
              _ = _ := by rw [h1, smul_neg, neg_smul]
          rw [hsolve]
          exact Submodule.smul_mem _ _ hnoncol_mem
      · rw [YoungTableau.isColumnStrict_iff] at hcs
        push Not at hcs
        obtain ⟨c₁, c₂, hcol, hrow, hle⟩ := hcs
        have hcne : c₁ ≠ c₂ := fun h ↦ by subst h; omega
        let m₁ := t c₁
        let m₂ := t c₂
        have hmne : m₁ ≠ m₂ := t.injective.ne hcne
        have hmlt : (m₂ : ℕ) < (m₁ : ℕ) :=
          lt_of_le_of_ne hle (fun h ↦ hmne (Fin.ext h.symm))
        let τ := Equiv.swap m₁ m₂
        have hcol_m : YoungTableau.colIndex t m₁ = YoungTableau.colIndex t m₂ := by
          simp [m₁, m₂, YoungTableau.colIndex_def, hcol]
        have hrow_m : YoungTableau.rowIndex t m₁ < YoungTableau.rowIndex t m₂ := by
          simpa [m₁, m₂, YoungTableau.rowIndex_def] using hrow
        have hquot : Submodule.mkQ (garnirMinSubmodule k μ) (columnTabloid k t) =
            - Submodule.mkQ (garnirMinSubmodule k μ)
                (columnTabloid k (YoungTableau.relabel τ t)) := by
          rw [columnTabloid_relabel_swap_of_colIndex_eq k hmne hcol_m, map_neg, neg_neg]
        rw [hquot]
        refine Submodule.neg_mem _ (ih (B - tableauWeight (YoungTableau.relabel τ t)) ?_
          (YoungTableau.relabel τ t) rfl)
        have hw_lt : tableauWeight t < tableauWeight (YoungTableau.relabel τ t) := by
          have hcol_eq : ∀ m : Fin μ.card,
              YoungTableau.colIndex (YoungTableau.relabel τ t) m = YoungTableau.colIndex t m := by
            intro m
            rw [YoungTableau.colIndex_relabel, Equiv.swap_inv]
            rcases eq_or_ne m m₁ with rfl | h1
            · rw [Equiv.swap_apply_left]; exact hcol_m.symm
            · rcases eq_or_ne m m₂ with rfl | h2
              · rw [Equiv.swap_apply_right]; exact hcol_m
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hrow_sum : (∑ m : Fin μ.card, YoungTableau.rowIndex t m * (m : ℕ)) <
              ∑ m : Fin μ.card, YoungTableau.rowIndex (YoungTableau.relabel τ t) m * (m : ℕ) := by
            let S : Finset (Fin μ.card) := {m₁, m₂}
            have hS_sub : S ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_sdiff hS_sub, ← Finset.sum_sdiff hS_sub]
            have hrest : ∑ m ∈ Finset.univ \ S,
                YoungTableau.rowIndex (YoungTableau.relabel τ t) m * (m : ℕ) =
                ∑ m ∈ Finset.univ \ S, YoungTableau.rowIndex t m * (m : ℕ) := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hnot : m ≠ m₁ ∧ m ≠ m₂ := by simpa [S] using (Finset.mem_sdiff.mp hm).2
              rw [YoungTableau.rowIndex_relabel, Equiv.swap_inv,
                Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
            rw [hrest, Finset.sum_pair hmne, Finset.sum_pair hmne]
            have hr1 : YoungTableau.rowIndex (YoungTableau.relabel τ t) m₁ =
                YoungTableau.rowIndex t m₂ := by
              rw [YoungTableau.rowIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left]
            have hr2 : YoungTableau.rowIndex (YoungTableau.relabel τ t) m₂ =
                YoungTableau.rowIndex t m₁ := by
              rw [YoungTableau.rowIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_right]
            rw [hr1, hr2]
            nlinarith
          unfold tableauWeight
          simp_rw [hcol_eq]
          omega
        have htot_le := tableauWeight_le (YoungTableau.relabel τ t)
        omega

private noncomputable def spechtBaseChangeEquiv (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    Representation.Equiv
      (Representation.baseChange k (spechtSubrepresentation (R := ℚ) μ).toRepresentation)
      (spechtSubrepresentation (R := k) μ).toRepresentation := by
  let embQ : (spechtSubrepresentation (R := ℚ) μ).toSubmodule →ₗ[ℚ]
      (permutationModule (R := ℚ) (shapePartition μ)).V :=
    (spechtSubrepresentation (R := ℚ) μ).toSubmodule.subtype
  have hembQ_inj : Function.Injective embQ := Submodule.subtype_injective _
  let embK : (k ⊗[ℚ] (spechtSubrepresentation (R := ℚ) μ).toSubmodule) →ₗ[k]
      (k ⊗[ℚ] (permutationModule (R := ℚ) (shapePartition μ)).V) :=
    LinearMap.baseChange k embQ
  have hembK_inj : Function.Injective embK :=
    Module.Flat.lTensor_preserves_injective_linearMap embQ hembQ_inj
  let bQ := permutationModuleBasis (R := ℚ) (shapePartition μ)
  let bK := permutationModuleBasis (R := k) (shapePartition μ)
  let evalK : (k ⊗[ℚ] (permutationModule (R := ℚ) (shapePartition μ)).V) ≃ₗ[k]
      (permutationModule (R := k) (shapePartition μ)).V :=
    (bQ.baseChange k).equiv bK (Equiv.refl _)
  have heval_tmul_single : ∀ (a : k)
      (x : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)),
      evalK (a ⊗ₜ[ℚ] MonoidAlgebra.single x (1 : ℚ)) = a • MonoidAlgebra.single x (1 : k) := by
    intro a x
    have h1 : (a ⊗ₜ[ℚ] MonoidAlgebra.single x (1 : ℚ)) =
        a • ((bQ.baseChange k) x) := by
      rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [h1, map_smul, Module.Basis.equiv_apply]
    rfl
  have heval_tmul_poly : ∀ (a : k) (t : YoungTableau μ),
      evalK (a ⊗ₜ[ℚ] YoungTableau.polytabloid (R := ℚ) t) =
        a • YoungTableau.polytabloid (R := k) t := by
    intro a t
    simp only [YoungTableau.polytabloid_eq_sum]
    rw [TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul, map_zsmul, heval_tmul_single,
      ← Int.cast_smul_eq_zsmul (R := k), smul_comm]
  have heval_equiv : ∀ σ : Equiv.Perm (Fin μ.card),
      evalK.toLinearMap ∘ₗ
        (Representation.baseChange k (permutationModule (R := ℚ) (shapePartition μ)).ρ σ) =
        (permutationModule (R := k) (shapePartition μ)).ρ σ ∘ₗ evalK.toLinearMap := by
    intro σ
    apply (bQ.baseChange k).ext
    intro x
    have hL : (bQ.baseChange k) x = 1 ⊗ₜ[ℚ] MonoidAlgebra.single x (1 : ℚ) := by
      rw [Module.Basis.baseChange_apply]; rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hL,
      Representation.baseChange_apply, LinearMap.baseChange_tmul,
      Representation.ofMulAction_single, heval_tmul_single, heval_tmul_single,
      one_smul, one_smul, Representation.ofMulAction_single]
  have hmem_span : ∀ (a : k) (w : (permutationModule (R := ℚ) (shapePartition μ)).V),
      w ∈ (spechtSubrepresentation (R := ℚ) μ).toSubmodule →
      evalK (a ⊗ₜ[ℚ] w) ∈ (spechtSubrepresentation (R := k) μ).toSubmodule := by
    intro a w hw
    rw [spechtSubrepresentation_toSubmodule] at hw ⊢
    induction hw using Submodule.span_induction generalizing a with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      rw [heval_tmul_poly]
      exact Submodule.smul_mem _ a (by
        rw [← spechtSubrepresentation_toSubmodule]
        exact polytabloid_mem_spechtSubrepresentation t)
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ (ihx a) (ihy a)
    | smul r x _ ihx =>
      rw [← TensorProduct.smul_tmul]
      exact ihx (r • a)
  let mapSpecht : (k ⊗[ℚ] (spechtSubrepresentation (R := ℚ) μ).toSubmodule) →ₗ[k]
      (spechtSubrepresentation (R := k) μ).toSubmodule :=
    (evalK.toLinearMap.comp embK).codRestrict
      (spechtSubrepresentation (R := k) μ).toSubmodule fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a w =>
        simpa [embK, embQ] using hmem_span a w.val w.property
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add]
        exact Submodule.add_mem _ ih₁ ih₂
  have hmap_inj : Function.Injective mapSpecht := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_codRestrict, LinearMap.ker_eq_bot]
    exact evalK.injective.comp hembK_inj
  have hmap_surj : Function.Surjective mapSpecht := by
    intro ⟨w, hw⟩
    rw [spechtSubrepresentation_toSubmodule] at hw
    suffices h : ∃ z : k ⊗[ℚ] (spechtSubrepresentation (R := ℚ) μ).toSubmodule,
        (evalK.toLinearMap.comp embK) z = w by
      obtain ⟨z, hz⟩ := h
      exact ⟨z, Subtype.ext hz⟩
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      refine ⟨1 ⊗ₜ[ℚ] ⟨YoungTableau.polytabloid (R := ℚ) t,
        polytabloid_mem_spechtSubrepresentation t⟩, ?_⟩
      change evalK (1 ⊗ₜ[ℚ] YoungTableau.polytabloid (R := ℚ) t) =
        YoungTableau.polytabloid (R := k) t
      rw [heval_tmul_poly, one_smul]
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨zx, hzx⟩ := ihx (by rwa [spechtSubrepresentation_toSubmodule])
      obtain ⟨zy, hzy⟩ := ihy (by rwa [spechtSubrepresentation_toSubmodule])
      exact ⟨zx + zy, by rw [map_add, hzx, hzy]⟩
    | smul a x hx ihx =>
      obtain ⟨zx, hzx⟩ := ihx (by rwa [spechtSubrepresentation_toSubmodule])
      exact ⟨a • zx, by rw [map_smul, hzx]⟩
  refine { toLinearEquiv := LinearEquiv.ofBijective mapSpecht ⟨hmap_inj, hmap_surj⟩,
           isIntertwining' := fun σ ↦ ?_ }
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Representation.baseChange_apply, LinearMap.baseChange_tmul]
    have hemb : embK (a ⊗ₜ[ℚ] ((spechtSubrepresentation (R := ℚ) μ).toRepresentation σ w)) =
        (Representation.baseChange k (permutationModule (R := ℚ) (shapePartition μ)).ρ σ)
          (embK (a ⊗ₜ[ℚ] w)) := by
      simp only [embK, embQ, Representation.baseChange_apply, LinearMap.baseChange_tmul]
      rfl
    change evalK (embK (a ⊗ₜ[ℚ]
        ((spechtSubrepresentation (R := ℚ) μ).toRepresentation σ w))) =
      (permutationModule (R := k) (shapePartition μ)).ρ σ
        (evalK (embK (a ⊗ₜ[ℚ] w)))
    rw [hemb]
    exact LinearMap.congr_fun (heval_equiv σ) (embK (a ⊗ₜ[ℚ] w))
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Representation.baseChange_apply] at ih₁ ih₂ ⊢
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

private theorem finrank_spechtSubrepresentation_of_charZero (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    Module.finrank k (spechtSubrepresentation (R := k) μ).toSubmodule = standardCount μ := by
  rw [← (spechtBaseChangeEquiv k μ).toLinearEquiv.finrank_eq, Module.finrank_baseChange,
    finrank_spechtSubrepresentation]

/-- **Kernel of `columnTabloidToSpecht` equals `garnirMinSubmodule`**: over any field `k` of
characteristic zero, $\ker(\Psi : M^\mu_k \twoheadrightarrow S^\mu_k) = G^{\mu,\min}_k$. -/
theorem ker_columnTabloidToSpecht_eq_garnirMinSubmodule (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    LinearMap.ker (columnTabloidToSpecht k μ).toLinearMap = garnirMinSubmodule k μ := by
  have hle := garnirMinSubmodule_le_ker_columnTabloidToSpecht k μ
  let desc : ((columnTabloidSpace k μ) ⧸ garnirMinSubmodule k μ) →ₗ[k]
      (spechtSubrepresentation (R := k) μ).toSubmodule :=
    Submodule.liftQ (garnirMinSubmodule k μ) (columnTabloidToSpecht k μ).toLinearMap hle
  have hdesc_surj : Function.Surjective desc := by
    intro w
    obtain ⟨v, rfl⟩ := columnTabloidToSpecht_surjective k μ w
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hfin_ge : Module.finrank k (spechtSubrepresentation (R := k) μ).toSubmodule ≤
      Module.finrank k ((columnTabloidSpace k μ) ⧸ garnirMinSubmodule k μ) :=
    LinearMap.finrank_le_finrank_of_surjective hdesc_surj
  have hfin_le : Module.finrank k ((columnTabloidSpace k μ) ⧸ garnirMinSubmodule k μ) ≤
      standardCount μ := by
    have hsp := finrank_range_le_card (R := k) (fun T : StandardYoungTableau μ ↦
      Submodule.Quotient.mk (p := garnirMinSubmodule k μ) (columnTabloid k T.toTableau))
    dsimp only [Set.finrank] at hsp
    rw [quotient_garnirMin_eq_span_standard k μ, finrank_top] at hsp
    exact hsp.trans (by rw [standardCount_def])
  have hfin_eq : Module.finrank k ((columnTabloidSpace k μ) ⧸ garnirMinSubmodule k μ) =
      Module.finrank k (spechtSubrepresentation (R := k) μ).toSubmodule :=
    le_antisymm (hfin_le.trans_eq (finrank_spechtSubrepresentation_of_charZero k μ).symm) hfin_ge
  have hdesc_inj : Function.Injective desc :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hdesc_surj
  refine le_antisymm ?_ hle
  intro v hv
  rw [← Submodule.Quotient.mk_eq_zero]
  exact hdesc_inj (by simpa [desc] using hv)

/-- **Kernel of `columnTabloidToSpecht` equals `garnirSubmodule`**: over any field `k` of
characteristic zero, $\ker(\Psi : M^\mu_k \twoheadrightarrow S^\mu_k) = G^\mu_k$. -/
theorem ker_columnTabloidToSpecht_eq_garnirSubmodule (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    LinearMap.ker (columnTabloidToSpecht k μ).toLinearMap = garnirSubmodule k μ :=
  (ker_columnTabloidToSpecht_eq_garnirMinSubmodule k μ).trans
    (garnirMinSubmodule_eq_garnirSubmodule k μ)

private noncomputable def quotientIntertwiningEquivOfKerEq
    {k G M N : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {ρ : Representation k G M} {σ : Representation k G N}
    (W : Subrepresentation ρ) (f : ρ.IntertwiningMap σ)
    (hker : LinearMap.ker f.toLinearMap = W.toSubmodule) (hsurj : Function.Surjective f) :
    Representation.Equiv W.quotient σ := by
  let desc : (M ⧸ W.toSubmodule) →ₗ[k] N := Submodule.liftQ W.toSubmodule f.toLinearMap hker.ge
  have hinj : Function.Injective desc := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  have hsurj' : Function.Surjective desc := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  refine { toLinearEquiv := LinearEquiv.ofBijective desc ⟨hinj, hsurj'⟩,
           isIntertwining' := fun g ↦ ?_ }
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  exact LinearMap.congr_fun (f.isIntertwining' g) x

private noncomputable def repEquivComp {k G H M N : Type*} [Ring k] [Monoid G] [Monoid H]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {ρ : Representation k G M} {σ : Representation k G N}
    (e : Representation.Equiv ρ σ) (φ : H →* G) :
    Representation.Equiv (ρ.comp φ) (σ.comp φ) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' h := e.isIntertwining' (φ h)

section FDRepIso
universe u v

private noncomputable def fdRepIsoOfEquiv {k : Type u} {G : Type v} [Field k] [Group G]
    {V W : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : Representation.Equiv ρ σ) :
    FDRep.of ρ ≅ FDRep.of σ :=
  Action.mkIso e.toLinearEquiv.toFGModuleCatIso fun g ↦
    FGModuleCat.hom_ext (by
      ext x
      exact LinearMap.congr_fun (e.isIntertwining' g) x)

end FDRepIso

/-- **Fulton's Garnir presentation (diagram-indexed)**: over any field `k` of characteristic zero,
$M^\mu_k / G^\mu_k \simeq_{k[S_n]} S^\mu_k$. -/
noncomputable def garnirQuotientEquivSpecht (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    Representation.Equiv (garnirSubrepresentation k μ).quotient
      (spechtSubrepresentation (R := k) μ).toRepresentation :=
  quotientIntertwiningEquivOfKerEq (garnirSubrepresentation k μ) (columnTabloidToSpecht k μ)
    ((ker_columnTabloidToSpecht_eq_garnirSubmodule k μ).trans
      (garnirSubrepresentation_toSubmodule k μ).symm)
    (columnTabloidToSpecht_surjective k μ)

/-- **Fulton's minimal Garnir presentation (diagram-indexed)**: over any field `k` of
characteristic zero, $M^\mu_k / G^{\mu,\min}_k \simeq_{k[S_n]} S^\mu_k$. -/
noncomputable def garnirMinQuotientEquivSpecht (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    Representation.Equiv (garnirMinSubrepresentation k μ).quotient
      (spechtSubrepresentation (R := k) μ).toRepresentation :=
  quotientIntertwiningEquivOfKerEq (garnirMinSubrepresentation k μ) (columnTabloidToSpecht k μ)
    ((ker_columnTabloidToSpecht_eq_garnirMinSubmodule k μ).trans
      (garnirMinSubrepresentation_toSubmodule k μ).symm)
    (columnTabloidToSpecht_surjective k μ)

/-- **Fulton's Garnir presentation (partition-indexed `FDRep`)**: over any field `k` of
characteristic zero, $M^\lambda_k / G^\lambda_k \cong S^\lambda_k$ in `FDRep k S_n`. -/
noncomputable def garnirQuotientIsoSpechtModule (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (lam : n.Partition) :
    garnirQuotientModule k lam ≅ spechtModule (R := k) lam :=
  fdRepIsoOfEquiv (repEquivComp (garnirQuotientEquivSpecht k (YoungDiagram.ofPartition lam))
    (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)

/-- **Fulton's minimal Garnir presentation (partition-indexed `FDRep`)**: over any field `k` of
characteristic zero, $M^\lambda_k / G^{\lambda,\min}_k \cong S^\lambda_k$ in `FDRep k S_n`. -/
noncomputable def garnirMinQuotientIsoSpechtModule (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (lam : n.Partition) :
    garnirMinQuotientModule k lam ≅ spechtModule (R := k) lam :=
  fdRepIsoOfEquiv (repEquivComp (garnirMinQuotientEquivSpecht k (YoungDiagram.ofPartition lam))
    (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)

/-- Over $\mathbb{C}$, the direct Specht module `spechtModule (R := ℂ) lam` is isomorphic in
`FDRep ℂ S_n` to the scalar-extended complex Specht module `spechtModuleℂ lam`. -/
noncomputable def spechtModuleComplexIsoSpechtModuleℂ {n : ℕ} (lam : n.Partition) :
    spechtModule (R := ℂ) lam ≅ spechtModuleℂ lam := by
  rw [TauCeti.spechtModuleℂ_def, FDRep.of_ρ', Representation.baseChange_comp]
  exact (fdRepIsoOfEquiv (repEquivComp (spechtBaseChangeEquiv ℂ (YoungDiagram.ofPartition lam))
    (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)).symm

/-- **Fulton's complex Garnir presentation**: $M^\lambda_{\mathbb{C}} / G^\lambda_{\mathbb{C}}
\cong S^\lambda_{\mathbb{C}}$ in `FDRep ℂ S_n`. -/
noncomputable def garnirQuotientℂIsoSpechtModuleℂ {n : ℕ} (lam : n.Partition) :
    garnirQuotientModule ℂ lam ≅ spechtModuleℂ lam :=
  garnirQuotientIsoSpechtModule ℂ lam ≪≫ spechtModuleComplexIsoSpechtModuleℂ lam

/-- **Fulton's complex minimal Garnir presentation**:
$M^\lambda_{\mathbb{C}} / G^{\lambda,\min}_{\mathbb{C}} \cong S^\lambda_{\mathbb{C}}$ in
`FDRep ℂ S_n`. -/
noncomputable def garnirMinQuotientℂIsoSpechtModuleℂ {n : ℕ} (lam : n.Partition) :
    garnirMinQuotientModule ℂ lam ≅ spechtModuleℂ lam :=
  garnirMinQuotientIsoSpechtModule ℂ lam ≪≫ spechtModuleComplexIsoSpechtModuleℂ lam

/-- **Fulton's Garnir quotient identified with the complexified Young-symmetrizer left ideal**:
for any tableau `t` of shape `lam`, $M^\lambda_{\mathbb{C}} / G^\lambda_{\mathbb{C}} \cong
\mathbb{C} \otimes_{\mathbb{Q}} (\mathbb{Q}[S_n] c_t)$ in `FDRep ℂ S_n`. -/
noncomputable def garnirQuotientℂIsoSpechtIdeal {n : ℕ} (lam : n.Partition)
    (t : YoungTableau (YoungDiagram.ofPartition lam)) :
    garnirQuotientModule ℂ lam ≅
      FDRep.of ((Representation.baseChange ℂ (YoungTableau.spechtIdealRep t).ρ).comp
        (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom) := by
  have hcomp : spechtModuleℂ lam ≅
      FDRep.of ((Representation.baseChange ℂ (YoungTableau.spechtIdealRep t).ρ).comp
        (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom) := by
    rw [TauCeti.spechtModuleℂ_def, FDRep.of_ρ', Representation.baseChange_comp]
    exact (fdRepIsoOfEquiv (repEquivComp
      ((YoungTableau.spechtIdealEquivSpechtSubrepresentation t).baseChange ℂ)
      (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)).symm
  exact garnirQuotientℂIsoSpechtModuleℂ lam ≪≫ hcomp

end FultonPresentation

end SymmetricGroup
