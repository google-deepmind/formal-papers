module

public import PaperLib.SetTheory.Descriptive.SelivanovHierarchy
public import PaperLib.Topology.Sets.LaxColimitForest
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.ScottTopology
public import TauCeti.SetTheory.Descriptive.EZero

import PaperLib.SetTheory.Descriptive.QuasiPolishBorel
import PaperLib.Topology.Instances.CantorSpace
import PaperLib.Topology.Instances.ExtendedNumber

/-!
# Quasi-Polish Lax Colimit Forests, Topologies on $\overline{\mathbb{N}}$, and Borel Sections

This module develops the quasi-Polish and Baire-category theory of lax colimit forests
`TopologicalSpace.LaxColimitForest π` and projective limits `TopologicalSpace.LaxColimitOmega π`
(reusing `PaperLib.Topology.Sets.LaxColimitForest`), Baire measurability across Selivanov's
transfinite Borel hierarchy alongside a Cantor Vitali non-Baire transversal witness, the Polish and
quasi-Polish structures of $\overline{\mathbb{N}}$ (`ℕ∞` under both the order topology and the Scott
topology `Topology.WithScott ℕ∞`), and Borel measurable sections for continuous surjections between
quasi-Polish spaces sending a countable open basis to Borel sets:
1. **Lax colimit forests and projective limits**: $\boldsymbol{\Pi}^0_2$ range formula
   `TopologicalSpace.range_laxColimitEval` in `ℕ → (ℕ → Prop)`, quasi-Polishness
   `TopologicalSpace.IsQuasiPolishSpace.laxColimitForest` and
   `TopologicalSpace.IsQuasiPolishSpace.laxColimitOmega`, topological embedding
   `TopologicalSpace.isEmbedding_laxColimitInr`, and dense $G_\delta$ structure
   (`TopologicalSpace.isGδ_laxColimitOmega`,
   `TopologicalSpace.dense_laxColimitOmega_of_denseRange`).
2. **Baire category and the property of Baire**: comeagerness of dense $\boldsymbol{\Pi}^0_2$ sets
   (`Descriptive.IsSelivanovPi0.mem_residual_of_dense`, `dense_iff_mem_residual`), meagerness of
   empty-interior $\boldsymbol{\Sigma}^0_2$ sets
   (`Descriptive.IsSelivanovSigma0.isMeagre_of_interior_eq_empty`),
   transfinite Baire measurability `Descriptive.IsSelivanovSigma0.baireMeasurableSet`, basic-open
   localization `BaireMeasurableSet.not_isMeagre_diff_iff_exists_basis`, and the non-Baire Cantor
   Vitali transversal `Descriptive.cantorVitaliSet`.
3. **Order and Scott topologies on `ℕ∞` and Borel measurable sections**: countable discrete
   quasi-Polish spaces, closed embedding `Descriptive.enatToCantor : ℕ∞ → (ℕ → Bool)`
   (`IsQuasiPolishSpace ℕ∞`, building on `ENat.instPolishSpace`), Sierpiński-cube embedding
   `Descriptive.withScottENatToCube` making
   `Topology.WithScott ℕ∞` quasi-Polish (`Descriptive.instIsQuasiPolishSpaceWithScottENat`), and
   Borel sections `Descriptive.exists_borel_section_of_isTopologicalBasis_measurableSet_image`.

## Main declarations

- `TopologicalSpace.laxColimitTopAt`, `TopologicalSpace.laxColimitBotAt`,
  `TopologicalSpace.range_laxColimitEval`, `TopologicalSpace.IsQuasiPolishSpace.laxColimitForest`,
  `TopologicalSpace.laxColimitInr`, `TopologicalSpace.isEmbedding_laxColimitInr`,
  `TopologicalSpace.isGδ_laxColimitOmega`, `TopologicalSpace.IsQuasiPolishSpace.laxColimitOmega`,
  `TopologicalSpace.dense_laxColimitOmega_of_denseRange`.
- `Descriptive.IsSelivanovPi0.mem_residual_of_dense`,
  `Descriptive.IsSelivanovPi0.dense_iff_mem_residual`,
  `Descriptive.IsSelivanovSigma0.isMeagre_of_interior_eq_empty`,
  `Descriptive.IsSelivanovSigma0.interior_eq_empty_iff_isMeagre`,
  `Descriptive.IsSelivanovSigma0.baireMeasurableSet`,
  `BaireMeasurableSet.not_isMeagre_diff_iff_exists_basis`, `Descriptive.cantorVitaliSet`,
  `Descriptive.not_baireMeasurableSet_cantorVitaliSet`.
- `Descriptive.isQuasiPolishSpace_of_countable_discrete`, `Descriptive.enatToCantor`,
  `Descriptive.isClosedEmbedding_enatToCantor`,
  `Descriptive.instIsQuasiPolishSpaceENat`, `Descriptive.withScottENatToCube`,
  `Descriptive.isEmbedding_withScottENatToCube`,
  `Descriptive.instIsQuasiPolishSpaceWithScottENat`,
  `Descriptive.exists_borel_section_of_isTopologicalBasis_measurableSet_image`.
-/

public section

open Set Function Filter TopologicalSpace Topology

/-! ### Quasi-Polishness of lax colimit forests and projective limits -/

namespace TopologicalSpace

/-- Subbasic open cylinder `{w : ℕ → ℕ → Prop | w m k}` in `ℕ → (ℕ → Prop)`. -/
@[expose]
def laxColimitTopAt (m k : ℕ) : Set (ℕ → ℕ → Prop) := {w | w m k}

theorem laxColimitTopAt_def (m k : ℕ) : laxColimitTopAt m k = {w : ℕ → ℕ → Prop | w m k} := rfl

@[simp, grind =] theorem mem_laxColimitTopAt_iff {m k : ℕ} {w : ℕ → ℕ → Prop} :
    w ∈ laxColimitTopAt m k ↔ w m k := Iff.rfl

/-- Subbasic closed cylinder `{w : ℕ → ℕ → Prop | ¬ w m k}` in `ℕ → (ℕ → Prop)`. -/
@[expose]
def laxColimitBotAt (m k : ℕ) : Set (ℕ → ℕ → Prop) := {w | ¬ w m k}

theorem laxColimitBotAt_def (m k : ℕ) : laxColimitBotAt m k = {w : ℕ → ℕ → Prop | ¬ w m k} := rfl

@[simp, grind =] theorem mem_laxColimitBotAt_iff {m k : ℕ} {w : ℕ → ℕ → Prop} :
    w ∈ laxColimitBotAt m k ↔ ¬ w m k := Iff.rfl

/-- Openness of `laxColimitTopAt m k` in `ℕ → (ℕ → Prop)`. -/
theorem isOpen_laxColimitTopAt (m k : ℕ) : IsOpen (laxColimitTopAt m k) :=
  continuous_Prop.mp ((continuous_apply k).comp (continuous_apply m))

/-- Closedness of `laxColimitBotAt m k` in `ℕ → (ℕ → Prop)`. -/
theorem isClosed_laxColimitBotAt (m k : ℕ) : IsClosed (laxColimitBotAt m k) :=
  (isOpen_laxColimitTopAt m k).isClosed_compl

/-- Explicit $\boldsymbol{\Pi}^0_2$ range characterization of `laxColimitEval π B` inside
`ℕ → (ℕ → Prop)` when each `B m` is an open topological basis of $T_0$ space `Y m` with
`B m 0 = univ` and each bonding map `π n` is continuous. -/
theorem range_laxColimitEval {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] [∀ n, T0Space (Y n)]
    {π : ∀ n, Y (n + 1) → Y n} (hπ : ∀ n, Continuous (π n)) {B : ∀ m, ℕ → Set (Y m)}
    (hB_zero : ∀ m, B m 0 = univ) (hB : ∀ m, IsTopologicalBasis (range (B m))) :
    range (laxColimitEval π B) =
      laxColimitTopAt 0 0 ∩ ((⋂ m : ℕ, laxColimitTopAt (m + 1) 0 ⇨ laxColimitTopAt m 0) ∩
      ((⋂ p : ℕ × ℕ, laxColimitTopAt p.1 p.2 ⇨ laxColimitTopAt p.1 0) ∩
      ((⋂ m : ℕ, laxColimitBotAt m 0 ∪
          (fun w : ℕ → ℕ → Prop ↦ w m) ⁻¹' range (sierpinskiEval (B m))) ∩
      ((⋂ p : ℕ × ℕ, (laxColimitTopAt (p.1 + 1) 0 ∩ laxColimitTopAt p.1 p.2) ⇨
          ⋃ l ∈ {l : ℕ | B (p.1 + 1) l ⊆ π p.1 ⁻¹' B p.1 p.2}, laxColimitTopAt (p.1 + 1) l) ∩
      (⋂ p : ℕ × ℕ,
        (⋃ l ∈ {l : ℕ | B (p.1 + 1) l ⊆ π p.1 ⁻¹' B p.1 p.2}, laxColimitTopAt (p.1 + 1) l) ⇨
          laxColimitTopAt p.1 p.2))))) := by
  have hB_open (m k : ℕ) : IsOpen (B m k) := (hB m).isOpen ⟨k, rfl⟩
  ext w
  simp only [mem_laxColimitTopAt_iff, mem_laxColimitBotAt_iff, mem_range, mem_inter_iff, mem_iInter,
    mem_himp_iff, mem_preimage, mem_union, mem_iUnion, exists_prop, Prod.forall, mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩
    simp only [laxColimitEval_apply, hB_zero]
    have hproj_succ (m : ℕ) (x : Y (m + 1)) : laxColimitProj π (Nat.le_succ m) x = π m x := by
      rw [laxColimitProj_step π (le_refl m) x, laxColimitProj_rfl]
    refine ⟨by rcases z with ⟨n, y⟩ | y <;> simp,
      ⟨fun m hm ↦ by
        rcases z with ⟨n, y⟩ | y
        · exact mem_laxColimitUp_inl.mpr ⟨Nat.le_of_succ_le (mem_laxColimitUp_inl.mp hm).1,
            mem_univ _⟩
        · exact mem_laxColimitUp_inr.mpr (mem_univ (y.eval m)),
      ⟨fun m k hmk ↦ by
        rcases z with ⟨n, y⟩ | y
        · exact mem_laxColimitUp_inl.mpr ⟨(mem_laxColimitUp_inl.mp hmk).1, mem_univ _⟩
        · exact mem_laxColimitUp_inr.mpr (mem_univ (y.eval m)),
      ⟨fun m ↦ ?_, ⟨fun m k ⟨hm1, hmk⟩ ↦ ?_, fun m k ⟨l, hl_sub, hml⟩ ↦ ?_⟩⟩⟩⟩⟩
    · by_cases hm : z ∈ laxColimitUp π m univ
      · refine Or.inr ?_
        rcases z with ⟨n, y⟩ | y
        · obtain ⟨hmn, _⟩ := mem_laxColimitUp_inl.mp hm
          refine ⟨laxColimitProj π hmn y, funext fun k ↦ propext ?_⟩
          rw [sierpinskiEval_apply, laxColimitEval_apply, mem_laxColimitUp_inl]
          exact ⟨fun hy ↦ ⟨hmn, hy⟩, fun ⟨_, hy⟩ ↦ hy⟩
        · refine ⟨y.eval m, funext fun k ↦ propext ?_⟩
          rw [sierpinskiEval_apply, laxColimitEval_apply, mem_laxColimitUp_inr]
      · exact Or.inl hm
    · rcases z with ⟨n, y⟩ | y
      · obtain ⟨hm1n, _⟩ := mem_laxColimitUp_inl.mp hm1
        obtain ⟨_, hyk⟩ := mem_laxColimitUp_inl.mp hmk
        have hy_pre : laxColimitProj π hm1n y ∈ π m ⁻¹' B m k := by
          rw [mem_preimage, ← hproj_succ m (laxColimitProj π hm1n y),
            laxColimitProj_trans π (Nat.le_succ m) hm1n y]
          exact hyk
        obtain ⟨_, ⟨l, rfl⟩, hyl, hl_sub⟩ :=
          (hB (m + 1)).exists_subset_of_mem_open hy_pre ((hB_open m k).preimage (hπ m))
        exact ⟨l, hl_sub, mem_laxColimitUp_inl.mpr ⟨hm1n, hyl⟩⟩
      · have hy_pre : y.eval (m + 1) ∈ π m ⁻¹' B m k := by
          rw [mem_preimage, y.map_eval m]; exact mem_laxColimitUp_inr.mp hmk
        obtain ⟨_, ⟨l, rfl⟩, hyl, hl_sub⟩ :=
          (hB (m + 1)).exists_subset_of_mem_open hy_pre ((hB_open m k).preimage (hπ m))
        exact ⟨l, hl_sub, mem_laxColimitUp_inr.mpr hyl⟩
    · rcases z with ⟨n, y⟩ | y
      · obtain ⟨hm1n, hyl⟩ := mem_laxColimitUp_inl.mp hml
        refine mem_laxColimitUp_inl.mpr ⟨Nat.le_of_succ_le hm1n, ?_⟩
        rw [← laxColimitProj_trans π (Nat.le_succ m) hm1n y, hproj_succ m]
        exact hl_sub hyl
      · refine mem_laxColimitUp_inr.mpr ?_
        rw [← y.map_eval m]; exact hl_sub (mem_laxColimitUp_inr.mp hml)
  · rintro ⟨h0, h_down, h_zero, h_eval, h_fwd, h_bwd⟩
    have h_le_top : ∀ ⦃m n : ℕ⦄, m ≤ n → w n 0 → w m 0 := fun m n hmn ↦ by
      induction hmn with
      | refl => exact id
      | step _ ih => exact fun hk1 ↦ ih (h_down _ hk1)
    have h_ex (m : ℕ) (hm : w m 0) : ∃ x : Y m, sierpinskiEval (B m) x = w m :=
      (h_eval m).resolve_left (not_not.mpr hm)
    let x_of (m : ℕ) (hm : w m 0) : Y m := (h_ex m hm).choose
    have hx_of (m : ℕ) (hm : w m 0) : sierpinskiEval (B m) (x_of m hm) = w m :=
      (h_ex m hm).choose_spec
    have h_compat (m : ℕ) (hm1 : w (m + 1) 0) :
        π m (x_of (m + 1) hm1) = x_of m (h_down m hm1) := by
      rw [(hB m).eq_iff_forall_mem_iff]; rintro _ ⟨k, rfl⟩
      have h1 : x_of m (h_down m hm1) ∈ B m k ↔ w m k := by
        have := congr_fun (hx_of m (h_down m hm1)) k
        rw [sierpinskiEval_apply] at this; exact iff_of_eq this
      have h2 : π m (x_of (m + 1) hm1) ∈ B m k ↔
          ∃ l, B (m + 1) l ⊆ π m ⁻¹' B m k ∧ w (m + 1) l := by
        rw [← mem_preimage]; refine ⟨fun h_pre ↦ ?_, fun ⟨l, hl_sub, hwl⟩ ↦ ?_⟩
        · obtain ⟨_, ⟨l, rfl⟩, hxl, hl_sub⟩ :=
            (hB (m + 1)).exists_subset_of_mem_open h_pre ((hB_open m k).preimage (hπ m))
          have hl_eq := congr_fun (hx_of (m + 1) hm1) l
          rw [sierpinskiEval_apply] at hl_eq
          exact ⟨l, hl_sub, hl_eq ▸ hxl⟩
        · have hl_eq := congr_fun (hx_of (m + 1) hm1) l
          rw [sierpinskiEval_apply] at hl_eq
          exact hl_sub (hl_eq.symm ▸ hwl)
      rw [h2, h1]; exact ⟨h_bwd m k, fun hmk ↦ h_fwd m k ⟨hm1, hmk⟩⟩
    have h_proj : ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (hn : w n 0),
        laxColimitProj π hmn (x_of n hn) = x_of m (h_le_top hmn hn) := by
      intro m n hmn; induction n with
      | zero => intro hn; obtain rfl := Nat.eq_zero_of_le_zero hmn; exact laxColimitProj_rfl π _
      | succ n ih =>
        intro hn1; by_cases hm : m ≤ n
        · rw [laxColimitProj_step π hm, h_compat n hn1, ih hm (h_down n hn1)]
        · obtain rfl : m = n + 1 := by omega
          exact laxColimitProj_rfl π _
    by_cases h_all : ∀ m : ℕ, w m 0
    · let yω : LaxColimitOmega π := ⟨fun m ↦ x_of m (h_all m), fun m ↦ h_compat m (h_all (m + 1))⟩
      refine ⟨.inr yω, funext fun m ↦ funext fun k ↦ propext ?_⟩
      have hm_eq := congr_fun (hx_of m (h_all m)) k
      rw [sierpinskiEval_apply] at hm_eq
      rw [laxColimitEval_apply, mem_laxColimitUp_inr]; exact iff_of_eq hm_eq
    · classical
      have h_ex_not : ∃ m : ℕ, ¬ w m 0 := not_forall.mp h_all
      let N := Nat.find h_ex_not
      have hN_spec : ¬ w N 0 := Nat.find_spec h_ex_not
      have hN_pos : 0 < N := Nat.pos_of_ne_zero fun hN0 ↦ hN_spec (hN0 ▸ h0)
      let n := N - 1
      have hn_top : w n 0 := by_contra fun hn_not ↦ Nat.find_min h_ex_not (by omega : n < N) hn_not
      refine ⟨.inl ⟨n, x_of n hn_top⟩, funext fun m ↦ funext fun k ↦ propext ?_⟩
      rw [laxColimitEval_apply, mem_laxColimitUp_inl]
      by_cases hmn : m ≤ n
      · have hm_eq := congr_fun (hx_of m (h_le_top hmn hn_top)) k
        rw [sierpinskiEval_apply] at hm_eq
        exact ⟨fun ⟨_, hyk⟩ ↦ hm_eq ▸ (h_proj hmn hn_top ▸ hyk),
          fun hwk ↦ ⟨hmn, by rw [h_proj hmn hn_top]; exact hm_eq.symm ▸ hwk⟩⟩
      · exact ⟨fun ⟨hmn', _⟩ ↦ False.elim (hmn hmn'),
          fun hmk ↦ False.elim (hN_spec (h_le_top (by omega : N ≤ m) (h_zero m k hmk)))⟩

/-- **Lax colimit forest quasi-Polishness theorem**: for any projective tower of quasi-Polish
spaces `Y n` with continuous bonding maps `π n : Y (n + 1) → Y n`, `LaxColimitForest π` is
quasi-Polish. -/
theorem IsQuasiPolishSpace.laxColimitForest {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    [∀ n, IsQuasiPolishSpace (Y n)] {π : ∀ n, Y (n + 1) → Y n} (hπ : ∀ n, Continuous (π n)) :
    IsQuasiPolishSpace (LaxColimitForest π) := by
  choose B hB_zero _ hB using fun m ↦ exists_nat_open_basis_zero_univ (Y m)
  refine IsQuasiPolishSpace.of_isEmbedding (isEmbedding_laxColimitEval hB_zero hB)
    (Descriptive.isSelivanovPi0_two_iff_isPi0Two.mp ?_)
  rw [range_laxColimitEval hπ hB_zero hB]
  refine (isOpen_laxColimitTopAt 0 0).isSelivanovPi0_two.inter
    (Descriptive.IsSelivanovPi0.inter ?_ (Descriptive.IsSelivanovPi0.inter ?_
      (Descriptive.IsSelivanovPi0.inter ?_ (Descriptive.IsSelivanovPi0.inter ?_ ?_))))
  · exact Descriptive.IsSelivanovPi0.iInter_nat fun m ↦
      (isOpen_laxColimitTopAt (m + 1) 0).isSelivanovPi0_two_himp (isOpen_laxColimitTopAt m 0)
  · exact Descriptive.IsSelivanovPi0.iInter (by norm_num) fun p ↦
      (isOpen_laxColimitTopAt p.1 p.2).isSelivanovPi0_two_himp (isOpen_laxColimitTopAt p.1 0)
  · exact Descriptive.IsSelivanovPi0.iInter_nat fun m ↦
      (isClosed_laxColimitBotAt m 0).isSelivanovPi0_two.union
        (((isEmbedding_sierpinskiEval (hB m)).isSelivanovPi0_two_range).preimage
          (continuous_apply m))
  · exact Descriptive.IsSelivanovPi0.iInter (by norm_num) fun p ↦
      ((isOpen_laxColimitTopAt (p.1 + 1) 0).inter
        (isOpen_laxColimitTopAt p.1 p.2)).isSelivanovPi0_two_himp
          (isOpen_biUnion fun l _ ↦ isOpen_laxColimitTopAt (p.1 + 1) l)
  · exact Descriptive.IsSelivanovPi0.iInter (by norm_num) fun p ↦
      (isOpen_biUnion fun l _ ↦ isOpen_laxColimitTopAt (p.1 + 1) l).isSelivanovPi0_two_himp
        (isOpen_laxColimitTopAt p.1 p.2)

/-- Canonical inclusion `LaxColimitOmega π → LaxColimitForest π` sending `y` to `.inr y`. -/
@[expose]
def laxColimitInr {Y : ℕ → Type*} (π : ∀ n, Y (n + 1) → Y n) (y : LaxColimitOmega π) :
    LaxColimitForest π := .inr y

theorem laxColimitInr_def {Y : ℕ → Type*} (π : ∀ n, Y (n + 1) → Y n) :
    laxColimitInr π = LaxColimitForest.inr := rfl

@[simp, grind =] theorem laxColimitInr_apply {Y : ℕ → Type*} (π : ∀ n, Y (n + 1) → Y n)
    (y : LaxColimitOmega π) : laxColimitInr π y = .inr y := rfl

/-- `laxColimitInr π : LaxColimitOmega π → LaxColimitForest π` is a topological embedding. -/
theorem isEmbedding_laxColimitInr {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (π : ∀ n, Y (n + 1) → Y n) : IsEmbedding (laxColimitInr π) := by
  have heval_cont : Continuous (LaxColimitOmega.eval (π := π)) :=
    (LaxColimitOmega.isInducing_eval π).continuous
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun _ _ h ↦ by injection h⟩
  · rintro _ ⟨W, hW, rfl⟩
    induction hW with
    | basic T hT_mem =>
      rcases hT_mem with ⟨m, U, hU, rfl⟩
      have hpre : laxColimitInr π ⁻¹' laxColimitUp π m U =
          ((fun p : ∀ n, Y n ↦ p m) ∘ LaxColimitOmega.eval) ⁻¹' U := by ext y; simp
      exact hpre ▸ hU.preimage ((continuous_apply m).comp heval_cont)
    | univ => exact isOpen_univ
    | inter _ _ _ _ ih1 ih2 => exact ih1.inter ih2
    | sUnion _ _ ih => rw [preimage_sUnion]; exact isOpen_biUnion fun T hT ↦ ih T hT
  · intro s hs
    obtain ⟨V, hV, rfl⟩ := (LaxColimitOmega.isInducing_eval π).isOpen_iff.mp hs
    rw [isOpen_pi_iff] at hV; rw [isOpen_induced_iff]
    choose I u hu hIu using fun x : LaxColimitOmega.eval (π := π) ⁻¹' V ↦ hV x.val.eval x.property
    refine ⟨⋃ x : LaxColimitOmega.eval (π := π) ⁻¹' V, ⋂ i ∈ I x, laxColimitUp π i (u x i),
      isOpen_iUnion fun x ↦ isOpen_biInter_finset fun i hi ↦ isOpen_laxColimitUp i (hu x i hi).1,
      ?_⟩
    ext y; simp only [mem_preimage, mem_iUnion, mem_iInter, Subtype.exists, laxColimitInr_apply,
      mem_laxColimitUp_inr]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hIu ⟨x, hx⟩ fun i hi ↦ hy i hi,
      fun hy ↦ ⟨y, hy, fun i hi ↦ (hu ⟨y, hy⟩ i hi).2⟩⟩

/-- `range (laxColimitInr π)` equals the countable intersection `⋂ n, laxColimitUp π n univ`. -/
theorem range_laxColimitOmega_eq_iInter {Y : ℕ → Type*} {π : ∀ n, Y (n + 1) → Y n} :
    range (laxColimitInr π) = ⋂ n : ℕ, laxColimitUp π n univ := by
  ext z; simp only [laxColimitInr_apply, mem_range, mem_iInter]
  rcases z with ⟨m, y⟩ | y
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨_, h⟩; cases h
    exact absurd (mem_laxColimitUp_inl.mp (h (m + 1))).1 (Nat.not_succ_le_self m)
  · exact ⟨fun _ n ↦ mem_laxColimitUp_inr.mpr (mem_univ (y.eval n)), fun _ ↦ ⟨y, rfl⟩⟩

/-- `range (laxColimitInr π)` is a $G_\delta$ subset of `LaxColimitForest π`. -/
theorem isGδ_laxColimitOmega {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    {π : ∀ n, Y (n + 1) → Y n} : IsGδ (range (laxColimitInr π)) :=
  range_laxColimitOmega_eq_iInter ▸ IsGδ.iInter fun n ↦ (isOpen_laxColimitUp n isOpen_univ).isGδ

/-- **Projective limit quasi-Polishness**: `LaxColimitOmega π` is quasi-Polish whenever every `Y n`
is quasi-Polish and every `π n` is continuous. -/
theorem IsQuasiPolishSpace.laxColimitOmega {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    [∀ n, IsQuasiPolishSpace (Y n)] {π : ∀ n, Y (n + 1) → Y n} (hπ : ∀ n, Continuous (π n)) :
    IsQuasiPolishSpace (LaxColimitOmega π) := by
  have _ : IsQuasiPolishSpace (LaxColimitForest π) := IsQuasiPolishSpace.laxColimitForest hπ
  exact IsQuasiPolishSpace.of_isEmbedding (isEmbedding_laxColimitInr π)
    (Descriptive.isSelivanovPi0_two_iff_isPi0Two.mp isGδ_laxColimitOmega.isSelivanovPi0_two)

/-- If each bonding map `π n` is continuous with dense range, then `laxColimitUp π n univ` is dense
in `LaxColimitForest π` for every `n : ℕ`. -/
theorem dense_laxColimitUp_univ_of_denseRange {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    {π : ∀ n, Y (n + 1) → Y n} (hπ_cont : ∀ n, Continuous (π n))
    (hπ_dense : ∀ n, DenseRange (π n)) (n : ℕ) : Dense (laxColimitUp π n univ) := by
  rw [(isTopologicalBasis_laxColimitUp hπ_cont).dense_iff]
  rintro _ ⟨m, U, hU_open, rfl⟩ ⟨z, hz⟩
  have hU_ne : U.Nonempty := by
    rcases z with ⟨k, y⟩ | y
    · exact ⟨laxColimitProj π (mem_laxColimitUp_inl.mp hz).1 y, (mem_laxColimitUp_inl.mp hz).2⟩
    · exact ⟨y.eval m, mem_laxColimitUp_inr.mp hz⟩
  by_cases hmn : m ≤ n
  · obtain ⟨y, hy⟩ := (denseRange_laxColimitProj hπ_cont hπ_dense hmn).exists_mem_open hU_open hU_ne
    exact ⟨.inl ⟨n, y⟩, mem_laxColimitUp_inl.mpr ⟨hmn, hy⟩,
      mem_laxColimitUp_inl.mpr ⟨le_rfl, mem_univ _⟩⟩
  · obtain ⟨y, hy⟩ := hU_ne
    exact ⟨.inl ⟨m, y⟩, mem_laxColimitUp_inl.mpr ⟨le_rfl, by simpa using hy⟩,
      mem_laxColimitUp_inl.mpr ⟨by omega, mem_univ _⟩⟩

/-- **Dense projective limit theorem**: if every `Y n` is quasi-Polish and every continuous bonding
map `π n` has dense range, then `range (laxColimitInr π)` is dense in `LaxColimitForest π`. -/
theorem dense_laxColimitOmega_of_denseRange {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    [∀ n, IsQuasiPolishSpace (Y n)] {π : ∀ n, Y (n + 1) → Y n} (hπ_cont : ∀ n, Continuous (π n))
    (hπ_dense : ∀ n, DenseRange (π n)) : Dense (range (laxColimitInr π)) := by
  have _ : IsQuasiPolishSpace (LaxColimitForest π) := IsQuasiPolishSpace.laxColimitForest hπ_cont
  exact range_laxColimitOmega_eq_iInter ▸
    dense_iInter_of_isOpen_nat (fun n ↦ isOpen_laxColimitUp n isOpen_univ)
      (dense_laxColimitUp_univ_of_denseRange hπ_cont hπ_dense)

end TopologicalSpace

/-! ### Baire category for $\boldsymbol{\Pi}^0_2$ / $\boldsymbol{\Sigma}^0_2$, Selivanov Baire
property, and Cantor Vitali transversal -/

/-- For open `A, B : Set Y`, if `A ⇨ B` is dense then `interior Aᶜ ∪ B ⊆ A ⇨ B` is open and
dense. -/
theorem IsOpen.exists_isOpen_dense_subset_himp {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    (hA : IsOpen A) (hB : IsOpen B) (hd : Dense (A ⇨ B)) :
    ∃ W : Set Y, IsOpen W ∧ Dense W ∧ W ⊆ A ⇨ B := by
  refine ⟨interior Aᶜ ∪ B, isOpen_interior.union hB, dense_iff_inter_open.mpr fun U hU hUne ↦ ?_,
    fun y hy hyA ↦ hy.elim (fun hi ↦ (interior_subset hi hyA).elim) id⟩
  by_cases hUA : (U ∩ A).Nonempty
  · obtain ⟨y, ⟨hyU, hyA⟩, hyImp⟩ := dense_iff_inter_open.mp hd (U ∩ A) (hU.inter hA) hUA
    exact ⟨y, hyU, Or.inr (mem_himp_iff.mp hyImp hyA)⟩
  · obtain ⟨y, hyU⟩ := hUne
    exact ⟨y, hyU, Or.inl (mem_interior.mpr ⟨U, fun z hzU hzA ↦ hUA ⟨z, hzU, hzA⟩, hU, hyU⟩)⟩

namespace Descriptive

section BairePropertyAndVitali
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The complement of any dense open subset `U : Set Y` is meager (`IsMeagre`). -/
theorem isMeagre_setOf_not_of_isOpen {U : Set Y} (hU : IsOpen U) (hd : Dense U) :
    IsMeagre {y : Y | y ∉ U} :=
  Filter.mem_of_superset (residual_of_dense_open hU hd) fun _ hx hnot ↦ hnot hx

/-- In any topological space `Y`, every dense `IsSelivanovPi0 2` subset is comeager
(`s ∈ residual Y`). -/
theorem IsSelivanovPi0.mem_residual_of_dense {s : Set Y} (hs : IsSelivanovPi0 2 s) (hd : Dense s) :
    s ∈ residual Y := by
  obtain ⟨A, B, hA, hB, rfl⟩ := isSelivanovPi0_two_iff.mp hs
  refine countable_iInter_mem.mpr fun i ↦ ?_
  obtain ⟨W, hWo, hWd, hWs⟩ :=
    IsOpen.exists_isOpen_dense_subset_himp (hA i) (hB i) (hd.mono (iInter_subset _ i))
  exact Filter.mem_of_superset (residual_of_dense_open hWo hWd) hWs

/-- Dually, in any topological space `Y`, every `IsSelivanovSigma0 2` subset with `interior s = ∅`
is meager (`IsMeagre s`). -/
theorem IsSelivanovSigma0.isMeagre_of_interior_eq_empty {s : Set Y} (hs : IsSelivanovSigma0 2 s)
    (hint : interior s = ∅) : IsMeagre s := by
  refine (isSelivanovPi0_compl_iff.mpr hs).mem_residual_of_dense
    (dense_iff_inter_open.mpr fun U hU ⟨y, hyU⟩ ↦ ?_)
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hy_int : y ∈ interior s := mem_interior.mpr
    ⟨U, fun z hzU ↦ by_contra fun hzs ↦ eq_empty_iff_forall_notMem.mp hemp z ⟨hzU, hzs⟩, hU, hyU⟩
  rw [hint] at hy_int; exact hy_int

/-- In a `BaireSpace Y`, `IsSelivanovPi0 2` subset `s` satisfies `Dense s ↔ s ∈ residual Y`. -/
theorem IsSelivanovPi0.dense_iff_mem_residual [BaireSpace Y] {s : Set Y}
    (hs : IsSelivanovPi0 2 s) : Dense s ↔ s ∈ residual Y :=
  ⟨hs.mem_residual_of_dense, dense_of_mem_residual⟩

/-- In a `BaireSpace Y`, an `IsSelivanovSigma0 2` set `s` has `interior s = ∅ ↔ IsMeagre s`. -/
theorem IsSelivanovSigma0.interior_eq_empty_iff_isMeagre [BaireSpace Y] {s : Set Y}
    (hs : IsSelivanovSigma0 2 s) : interior s = ∅ ↔ IsMeagre s := by
  refine ⟨hs.isMeagre_of_interior_eq_empty, fun h ↦ eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
  obtain ⟨z, hz_int, hzs⟩ :=
    dense_iff_inter_open.mp (dense_of_mem_residual h) (interior s) isOpen_interior ⟨y, hy⟩
  exact hzs (interior_subset hz_int)

/-- **Transfinite Baire property theorem**: every `IsSelivanovSigma0 α` set in any topological space
`Z` has the property of Baire (`BaireMeasurableSet`). -/
theorem IsSelivanovSigma0.baireMeasurableSet {α : Ordinal.{0}} {E : Set Z}
    (hE : IsSelivanovSigma0 α E) : BaireMeasurableSet E := by
  borelize Z; exact hE.measurableSet.baireMeasurableSet

/-- Every `IsSelivanovPi0 α` set in any topological space `Z` is `BaireMeasurableSet`. -/
theorem IsSelivanovPi0.baireMeasurableSet {α : Ordinal.{0}} {E : Set Z}
    (hE : IsSelivanovPi0 α E) : BaireMeasurableSet E :=
  (IsSelivanovSigma0.baireMeasurableSet hE).of_compl

/-- Every `IsSelivanovDelta0 α` set in any topological space `Z` is `BaireMeasurableSet`. -/
theorem IsSelivanovDelta0.baireMeasurableSet {α : Ordinal.{0}} {E : Set Z}
    (hE : IsSelivanovDelta0 α E) : BaireMeasurableSet E :=
  (isSelivanovDelta0_iff.mp hE).1.baireMeasurableSet

/-- **Localization of non-meager differences**: in a `BaireSpace Z` with topological basis `𝒲`, for
Baire-measurable `A, B : Set Z`, `¬ IsMeagre (A \ B)` iff some `W ∈ 𝒲` has `W ∩ A` non-meager and
`W ∩ B` meager. -/
theorem _root_.BaireMeasurableSet.not_isMeagre_diff_iff_exists_basis [BaireSpace Z]
    {𝒲 : Set (Set Z)} (h𝒲 : IsTopologicalBasis 𝒲) {A B : Set Z}
    (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B) :
    ¬ IsMeagre (A \ B) ↔ ∃ W ∈ 𝒲, ¬ IsMeagre (W ∩ A) ∧ IsMeagre (W ∩ B) := by
  have hsymm_meagre : ∀ {S U : Set Z}, S =ᵇ U → IsMeagre (symmDiff S U) := fun {S U} hSU ↦ by
    rw [IsMeagre]
    refine Filter.mem_of_superset (Filter.eventuallyEqSet_iff.mp hSU) fun x hx ↦ ?_
    rintro (⟨hxS, hxU⟩ | ⟨hxU, hxS⟩) <;> [exact hxU (hx.mp hxS); exact hxS (hx.mpr hxU)]
  refine ⟨fun h_nm ↦ ?_, fun ⟨W, _, hWA_nm, hWB_m⟩ hAB_m ↦
    hWA_nm ((hAB_m.union hWB_m).mono fun x ⟨hxW, hxA⟩ ↦
      by_cases (fun hxB : x ∈ B ↦ Or.inr ⟨hxW, hxB⟩) fun hxB ↦ Or.inl ⟨hxA, hxB⟩)⟩
  obtain ⟨UA, hUA_open, hA_eq⟩ := hA.residualEq_isOpen
  obtain ⟨UB, hUB_open, hB_eq⟩ := hB.residualEq_isOpen
  have hUA_m := hsymm_meagre hA_eq
  have hUB_m := hsymm_meagre hB_eq
  have hcl_m : IsMeagre (closure UB \ UB) := by
    refine ((isClosed_closure.sdiff hUB_open).isNowhereDense_iff.mpr
      (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)).isMeagre
    obtain ⟨y, hyInt, hyUB⟩ := mem_closure_iff.mp (interior_subset hx).1
      (interior (closure UB \ UB)) isOpen_interior hx
    exact (interior_subset hyInt).2 hyUB
  have h_open_nm : ¬ IsMeagre (UA \ closure UB) := fun h_m ↦
    h_nm (((h_m.union hUA_m).union (hUB_m.union hcl_m)).mono fun x ⟨hxA, hxB⟩ ↦ by
      by_cases hxUA : x ∈ UA
      · by_cases hx_cl : x ∈ closure UB
        · by_cases hxUB : x ∈ UB
          · exact Or.inr (Or.inl (Or.inr ⟨hxUB, hxB⟩))
          · exact Or.inr (Or.inr ⟨hx_cl, hxUB⟩)
        · exact Or.inl (Or.inl ⟨hxUA, hx_cl⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨hxA, hxUA⟩)))
  obtain ⟨z, hz⟩ := nonempty_of_not_isMeagre h_open_nm
  obtain ⟨W, hW_mem, hzW, hW_sub⟩ :=
    h𝒲.exists_subset_of_mem_open hz (hUA_open.sdiff isClosed_closure)
  refine ⟨W, hW_mem, fun hWA_m ↦ not_isMeagre_of_isOpen (h𝒲.isOpen hW_mem) ⟨z, hzW⟩
    ((hWA_m.union hUA_m).mono fun x hxW ↦
      by_cases (fun hxA : x ∈ A ↦ Or.inl ⟨hxW, hxA⟩)
        fun hxA ↦ Or.inr (Or.inr ⟨(hW_sub hxW).1, hxA⟩)),
    hUB_m.mono fun x ⟨hxW, hxB⟩ ↦ Or.inl ⟨hxB, fun h ↦ (hW_sub hxW).2 (subset_closure h)⟩⟩

/-- Vitali transversal `range Quotient.out` for `TauCeti.eZero` in Cantor space `ℕ → Bool`. -/
@[expose]
noncomputable def cantorVitaliSet : Set (ℕ → Bool) :=
  range (@Quotient.out (ℕ → Bool) TauCeti.eZero)

theorem cantorVitaliSet_def :
    cantorVitaliSet = range (@Quotient.out (ℕ → Bool) TauCeti.eZero) := rfl

@[simp, grind =] theorem mem_cantorVitaliSet_iff {x : ℕ → Bool} :
    x ∈ cantorVitaliSet ↔ ∃ q : Quotient TauCeti.eZero, q.out = x := mem_range

/-- `cantorVitaliSet` is non-meager in `ℕ → Bool`. -/
theorem not_isMeagre_cantorVitaliSet : ¬ IsMeagre cantorVitaliSet := fun hm ↦ by
  have h_univ : (univ : Set (ℕ → Bool)) ⊆
      ⋃ s : Finset ℕ, PiNat.flipSet s ⁻¹' cantorVitaliSet := fun x _ ↦ by
    let q : Quotient TauCeti.eZero := @Quotient.mk' (ℕ → Bool) TauCeti.eZero x
    have hxout : TauCeti.eZero x (@Quotient.out (ℕ → Bool) TauCeti.eZero q) :=
      @Quotient.exact (ℕ → Bool) TauCeti.eZero _ _
        (@Quotient.out_eq (ℕ → Bool) TauCeti.eZero q).symm
    obtain ⟨s, hs⟩ := PiNat.tailEquiv_bool_iff_exists_flipSet.mp
      (PiNat.tailEquiv_bool_iff_eZero.mpr hxout)
    exact mem_iUnion.mpr ⟨s, q, hs.symm⟩
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
    ((isMeagre_iUnion fun s ↦ hm.preimage_of_isOpenMap (PiNat.flipSet s).continuous
      (PiNat.flipSet s).isOpenMap).mono h_univ)

/-- Negative witness: the Cantor Vitali transversal `cantorVitaliSet` fails `BaireMeasurableSet`. -/
theorem not_baireMeasurableSet_cantorVitaliSet : ¬ BaireMeasurableSet cantorVitaliSet :=
  fun hBM ↦ by
  obtain ⟨U, hU_open, h_eq⟩ := hBM.residualEq_isOpen
  have h_meagre : IsMeagre (symmDiff cantorVitaliSet U) := by
    rw [IsMeagre]
    refine Filter.mem_of_superset (Filter.eventuallyEqSet_iff.mp h_eq) fun x hx ↦ ?_
    rintro (⟨hxV, hxU⟩ | ⟨hxU, hxV⟩) <;> [exact hxU (hx.mp hxV); exact hxV (hx.mpr hxU)]
  by_cases hU_emp : U = ∅
  · subst hU_emp
    exact not_isMeagre_cantorVitaliSet (h_meagre.mono fun _ hx ↦ Or.inl ⟨hx, False.elim⟩)
  · obtain ⟨x₀, hx₀⟩ := ne_empty_iff_nonempty.mp hU_emp
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU_open x₀ hx₀
    let C : Set (ℕ → Bool) := ⋂ i ∈ I, (fun x : ℕ → Bool ↦ x i) ⁻¹' {x₀ i}
    have hC_open : IsOpen C := isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete ({x₀ i} : Set Bool)).preimage (continuous_apply i)
    have hCU : C ⊆ U := fun x hx ↦ hIu fun i hi ↦ by
      have hxi : x i = x₀ i := mem_iInter₂.mp hx i hi
      rw [hxi]; exact (hu i hi).2
    let m : ℕ := I.sup (· + 1)
    have hm_not : m ∉ I := fun hmI ↦ Nat.lt_irrefl m
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Finset.le_sup (f := (· + 1)) hmI))
    let φ := PiNat.flipSet {m}
    have hCV_m : IsMeagre (C \ cantorVitaliSet) :=
      h_meagre.mono fun x ⟨hxC, hxV⟩ ↦ Or.inr ⟨hCU hxC, hxV⟩
    have hφCV_m : IsMeagre (φ ⁻¹' (C \ cantorVitaliSet)) :=
      hCV_m.preimage_of_isOpenMap φ.continuous φ.isOpenMap
    refine not_isMeagre_of_isOpen hC_open ⟨x₀, mem_iInter₂.mpr fun _ _ ↦ rfl⟩
      ((hCV_m.union hφCV_m).mono fun x hxC ↦ ?_)
    by_cases hxV : x ∈ cantorVitaliSet
    · refine Or.inr ⟨mem_iInter₂.mpr fun i hi ↦ ?_, ?_⟩
      · have him : i ≠ m := fun h ↦ hm_not (h ▸ hi)
        have hxi : x i = x₀ i := mem_iInter₂.mp hxC i hi
        simp [φ, him, hxi]
      · rintro ⟨q₂, hq₂⟩; obtain ⟨q₁, hq₁⟩ := hxV
        have h_ev : TauCeti.eZero (φ x) x := by
          dsimp only [φ]
          rw [PiNat.flipSet_singleton]
          exact TauCeti.eZero_flipAt m x
        have h1 := (@Quotient.out_eq (ℕ → Bool) TauCeti.eZero q₁).symm
        have h2 := (@Quotient.out_eq (ℕ → Bool) TauCeti.eZero q₂).symm
        rw [hq₁] at h1; rw [hq₂] at h2
        have hq_eq : q₂ = q₁ :=
          h2.trans ((@Quotient.sound (ℕ → Bool) TauCeti.eZero _ _ h_ev).trans h1.symm)
        have h_at_m : PiNat.flipSet {m} x m = x m :=
          congr_fun (hq₂.symm.trans (hq_eq ▸ hq₁)) m
        simp at h_at_m
    · exact Or.inl ⟨hxC, hxV⟩

/-- In a second-countable $T_0$ space `Z`, every singleton `{z}` belongs to `IsSelivanovPi0 2`. -/
theorem isSelivanovPi0_two_singleton [T0Space Z] [SecondCountableTopology Z] (z : Z) :
    IsSelivanovPi0 2 ({z} : Set Z) :=
  (show ({z} : Set Z) = (fun y : Z ↦ (y, z)) ⁻¹' diagonal Z by ext; simp) ▸
    isSelivanovPi0_two_diagonal.preimage (continuous_id.prodMk continuous_const)

end BairePropertyAndVitali

/-! ### Order and Scott topologies on `ℕ∞` and Borel measurable sections -/

section ENatScottAndBorelSections

/-- Every countable discrete topological space is a `PolishSpace`. -/
theorem polishSpace_of_countable_discrete (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] : PolishSpace A :=
  have _ : FirstCountableTopology A :=
    ⟨fun a ↦ ⟨{({a} : Set A)}, countable_singleton _, by simp [nhds_discrete]⟩⟩
  { toSecondCountableTopology := inferInstance
    toIsCompletelyMetrizableSpace := IsCompletelyMetrizableSpace.discrete }

/-- Every countable discrete topological space is quasi-Polish (`IsQuasiPolishSpace`). -/
theorem isQuasiPolishSpace_of_countable_discrete (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] : IsQuasiPolishSpace A :=
  have _ : PolishSpace A := polishSpace_of_countable_discrete A
  inferInstance

/-- For every `n : ℕ`, `Ici (n : ℕ∞)` is clopen in the order topology on `ℕ∞`. -/
theorem isClopen_Ici_natCast_enat (n : ℕ) : IsClopen (Ici (n : ℕ∞)) := by
  refine ⟨isClosed_Ici, ?_⟩
  cases n with
  | zero =>
    have h_univ : Ici ((0 : ℕ) : ℕ∞) = univ := eq_univ_of_forall fun x : ℕ∞ ↦ OrderBot.bot_le x
    exact h_univ ▸ isOpen_univ
  | succ k =>
    have h_ioi : Ici ((k + 1 : ℕ) : ℕ∞) = Ioi (k : ℕ∞) := by
      ext x; simp [ENat.add_one_le_iff (ENat.natCast_ne_top k)]
    exact h_ioi ▸ isOpen_Ioi

/-- For every `n : ℕ`, `Iio (n : ℕ∞)` is clopen in the order topology on `ℕ∞`. -/
theorem isClopen_Iio_natCast_enat (n : ℕ) : IsClopen (Iio (n : ℕ∞)) :=
  (compl_Ici (a := (n : ℕ∞))).symm ▸ (isClopen_Ici_natCast_enat n).compl

/-- Unary indicator map `ℕ∞ → (ℕ → Bool)` sending `N` to `fun n ↦ decide ((n : ℕ∞) < N)`. -/
@[expose]
def enatToCantor (N : ℕ∞) (n : ℕ) : Bool := decide ((n : ℕ∞) < N)

@[simp, grind =] theorem enatToCantor_apply (N : ℕ∞) (n : ℕ) :
    enatToCantor N n = decide ((n : ℕ∞) < N) := rfl

/-- `enatToCantor` is injective. -/
theorem injective_enatToCantor : Injective enatToCantor := fun N₁ N₂ h ↦ by
  refine le_antisymm ?_ ?_
  · by_contra hlt; rw [not_le] at hlt
    lift N₂ to ℕ using hlt.ne_top
    have h₁ : enatToCantor N₁ N₂ = true := decide_eq_true hlt
    have h₂ : enatToCantor (N₂ : ℕ∞) N₂ = false := decide_eq_false (lt_irrefl _)
    exact Bool.false_ne_true (h₂.symm.trans ((congr_fun h.symm N₂).trans h₁))
  · by_contra hlt; rw [not_le] at hlt
    lift N₁ to ℕ using hlt.ne_top
    have h₂ : enatToCantor N₂ N₁ = true := decide_eq_true hlt
    have h₁ : enatToCantor (N₁ : ℕ∞) N₁ = false := decide_eq_false (lt_irrefl _)
    exact Bool.false_ne_true (h₁.symm.trans ((congr_fun h N₁).trans h₂))

/-- Continuity of `enatToCantor : ℕ∞ → (ℕ → Bool)` for the order topology on `ℕ∞`. -/
theorem continuous_enatToCantor : Continuous enatToCantor := by
  refine continuous_pi fun n ↦ continuous_def.mpr fun s _ ↦ ?_
  have ht : IsOpen ((fun N : ℕ∞ ↦ enatToCantor N n) ⁻¹' {true}) :=
    (show (fun N : ℕ∞ ↦ enatToCantor N n) ⁻¹' {true} = Ici ((n + 1 : ℕ) : ℕ∞) by
      ext N; simp [ENat.add_one_le_iff (ENat.natCast_ne_top n)]) ▸
      (isClopen_Ici_natCast_enat (n + 1)).2
  have hf : IsOpen ((fun N : ℕ∞ ↦ enatToCantor N n) ⁻¹' {false}) :=
    (show (fun N : ℕ∞ ↦ enatToCantor N n) ⁻¹' {false} = Iio ((n + 1 : ℕ) : ℕ∞) by
      ext N; simp [ENat.lt_add_one_iff (ENat.natCast_ne_top n)]) ▸
      (isClopen_Iio_natCast_enat (n + 1)).2
  have hs : s = ⋃ b ∈ s, ({b} : Set Bool) := by ext; simp
  rw [hs, preimage_iUnion₂]
  exact isOpen_biUnion fun b _ ↦ by cases b <;> [exact hf; exact ht]

/-- `enatToCantor : ℕ∞ → (ℕ → Bool)` is a closed embedding (`IsClosedEmbedding`). -/
theorem isClosedEmbedding_enatToCantor : IsClosedEmbedding enatToCantor := by
  have hrange : range enatToCantor =
      ⋂ n : ℕ, {x : ℕ → Bool | x (n + 1) = false ∨ x n = true} := by
    ext x; simp only [mem_range, mem_iInter, mem_ofPred_eq]; constructor
    · rintro ⟨N, rfl⟩ n; simp only [enatToCantor_apply]
      by_cases h : ((n + 1 : ℕ) : ℕ∞) < N
      · exact Or.inr (decide_eq_true ((Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans h))
      · exact Or.inl (decide_eq_false h)
    · intro hx
      have hdown : ∀ {k m : ℕ}, k ≤ m → x m = true → x k = true := fun {k m} hkm ↦ by
        induction hkm with
        | refl => exact id
        | step _ ih => exact fun hm ↦ ih ((hx _).resolve_left (by simp [hm]))
      by_cases hall : ∀ n : ℕ, x n = true
      · exact ⟨⊤, funext fun n ↦ (decide_eq_true (ENat.natCast_lt_top n)).trans (hall n).symm⟩
      · classical
        have hex : ∃ n : ℕ, x n ≠ true := not_forall.mp hall
        let m₀ := Nat.find hex
        refine ⟨(m₀ : ℕ∞), funext fun n ↦ ?_⟩
        by_cases hlt : n < m₀
        · have hxn : x n = true := by_contra (Nat.find_min hex hlt)
          exact (decide_eq_true (Nat.cast_lt.mpr hlt)).trans hxn.symm
        · have hxnot : x n ≠ true := fun ht ↦ Nat.find_spec hex (hdown (not_lt.mp hlt) ht)
          have hxf : x n = false := Bool.eq_false_iff.mpr hxnot
          exact (decide_eq_false (not_lt.mpr (Nat.cast_le.mpr (not_lt.mp hlt)))).trans hxf.symm
  have hcl : IsClosed (range enatToCantor) := hrange ▸ isClosed_iInter fun n ↦ by
    change IsClosed ((fun x : ℕ → Bool ↦ x (n + 1)) ⁻¹' {false} ∪
      (fun x : ℕ → Bool ↦ x n) ⁻¹' {true})
    exact ((isClosed_discrete ({false} : Set Bool)).preimage (continuous_apply (n + 1))).union
      ((isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply n))
  have hind : IsInducing enatToCantor := by
    refine ⟨le_antisymm continuous_enatToCantor.le_induced ?_⟩
    change TopologicalSpace.induced enatToCantor inferInstance ≤ Preorder.topology ℕ∞
    rw [Preorder.topology, le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨a, rfl | rfl⟩
    · cases a with
      | top =>
        have hemp : Ioi (⊤ : ℕ∞) = ∅ := by ext; simp
        exact hemp ▸ ⟨∅, isOpen_empty, rfl⟩
      | coe n =>
        refine ⟨(fun x : ℕ → Bool ↦ x n) ⁻¹' {true},
          (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply n), ?_⟩
        ext N; simp
    · cases a with
      | top =>
        refine ⟨⋃ n : ℕ, (fun x : ℕ → Bool ↦ x n) ⁻¹' {false}, isOpen_iUnion fun n ↦
          (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply n), ?_⟩
        ext N; simp only [mem_preimage, mem_iUnion, mem_singleton_iff, enatToCantor_apply,
          decide_eq_false_iff_not, not_lt, mem_Iio, lt_top_iff_ne_top]
        exact ⟨fun ⟨n, hn⟩ htop ↦ ENat.natCast_ne_top n (top_unique (htop ▸ hn)),
          fun hne ↦ by lift N to ℕ using hne; exact ⟨N, le_rfl⟩⟩
      | coe n =>
        cases n with
        | zero =>
          have hemp : Iio ((0 : ℕ) : ℕ∞) = ∅ := by ext; simp
          exact hemp ▸ ⟨∅, isOpen_empty, rfl⟩
        | succ k =>
          refine ⟨(fun x : ℕ → Bool ↦ x k) ⁻¹' {false},
            (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply k), ?_⟩
          ext N; simp [ENat.lt_add_one_iff (ENat.natCast_ne_top k)]
  exact ⟨⟨hind, injective_enatToCantor⟩, hcl⟩

/-- Clopen subsets form a topological basis for the order topology on `ℕ∞`. -/
theorem isTopologicalBasis_isClopen_enat : IsTopologicalBasis {U : Set ℕ∞ | IsClopen U} :=
  isClosedEmbedding_enatToCantor.isInducing.isTopologicalBasis_isClopen
    (isTopologicalBasis_isClopen_pi fun _ ↦ isTopologicalBasis_isClopen_of_discreteTopology Bool)

/-- `ℕ∞` with its order topology is quasi-Polish (`IsQuasiPolishSpace ℕ∞`). -/
instance instIsQuasiPolishSpaceENat : IsQuasiPolishSpace ℕ∞ := inferInstance

/-- Unary Sierpiński-cube map `Topology.WithScott ℕ∞ → (ℕ → Prop)` sending `N` to
`fun n ↦ (n : ℕ∞) < WithScott.ofScott N`. -/
@[expose]
def withScottENatToCube (N : WithScott ℕ∞) (n : ℕ) : Prop := (n : ℕ∞) < WithScott.ofScott N

theorem withScottENatToCube_def (N : WithScott ℕ∞) (n : ℕ) :
    withScottENatToCube N n = ((n : ℕ∞) < WithScott.ofScott N) := rfl

@[simp, grind =] theorem withScottENatToCube_apply (N : WithScott ℕ∞) (n : ℕ) :
    withScottENatToCube N n ↔ (n : ℕ∞) < WithScott.ofScott N := Iff.rfl

/-- `withScottENatToCube : WithScott ℕ∞ → (ℕ → Prop)` is a topological embedding. -/
theorem isEmbedding_withScottENatToCube : IsEmbedding withScottENatToCube := by
  have hinj : Injective withScottENatToCube := fun N₁ N₂ h ↦ WithScott.ofScott_inj.mp <| by
    refine le_antisymm ?_ ?_
    · by_contra hlt; rw [not_le] at hlt
      lift WithScott.ofScott N₂ to ℕ using hlt.ne_top with m hm
      have h1 : withScottENatToCube N₁ m := withScottENatToCube_apply N₁ m |>.mpr hlt
      have h2 : ¬ withScottENatToCube N₂ m := by simp [← hm]
      exact h2 ((congr_fun h m).mp h1)
    · by_contra hlt; rw [not_le] at hlt
      lift WithScott.ofScott N₁ to ℕ using hlt.ne_top with m hm
      have h2 : withScottENatToCube N₂ m := withScottENatToCube_apply N₂ m |>.mpr hlt
      have h1 : ¬ withScottENatToCube N₁ m := by simp [← hm]
      exact h1 ((congr_fun h m).mpr h2)
  have hopen_ray (n : ℕ) : IsOpen {N : WithScott ℕ∞ | withScottENatToCube N n} := by
    have h_eq : {N : WithScott ℕ∞ | withScottENatToCube N n} =
        (Iic (WithScott.toScott (n : ℕ∞)))ᶜ := by
      ext N; change (n : ℕ∞) < WithScott.ofScott N ↔ ¬ WithScott.ofScott N ≤ (n : ℕ∞)
      exact not_le.symm
    exact h_eq ▸ isClosed_Iic.isOpen_compl
  have hcont : Continuous withScottENatToCube :=
    continuous_pi fun n ↦ continuous_Prop.mpr (hopen_ray n)
  refine ⟨⟨le_antisymm hcont.le_induced fun U hU ↦ isOpen_induced_iff.mpr ?_⟩, hinj⟩
  have hU_enat : @IsOpen ℕ∞ (scott ℕ∞ univ) (WithScott.toScott ⁻¹' U) := hU
  have hU' := (@IsScott.isOpen_iff_Iic_compl_or_univ ℕ∞ _ (scott ℕ∞ univ)
    (@IsScott.mk ℕ∞ univ _ (scott ℕ∞ univ) rfl) (WithScott.toScott ⁻¹' U)).mp hU_enat
  rcases hU' with huniv | ⟨a, ha⟩
  · refine ⟨univ, isOpen_univ, ?_⟩
    ext N; simpa using (Set.ext_iff.mp huniv (WithScott.ofScott N)).symm
  · cases a with
    | top =>
      refine ⟨∅, isOpen_empty, ?_⟩
      ext N; simpa [le_top] using Set.ext_iff.mp ha (WithScott.ofScott N)
    | coe n =>
      refine ⟨{f : ℕ → Prop | f n}, continuous_Prop.mp (continuous_apply n), ?_⟩
      ext N; simpa [not_le] using Set.ext_iff.mp ha (WithScott.ofScott N)

/-- Explicit $\boldsymbol{\Pi}^0_2$ range of `withScottENatToCube` in `ℕ → Prop`. -/
theorem range_withScottENatToCube :
    range withScottENatToCube = ⋂ n : ℕ, ({f : ℕ → Prop | f (n + 1)} ⇨ {f : ℕ → Prop | f n}) := by
  ext f; simp only [mem_range, mem_iInter, mem_himp_iff, mem_ofPred_eq]; constructor
  · rintro ⟨N, rfl⟩ n hn
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans hn
  · intro hf
    have hdown : ∀ {k m : ℕ}, k ≤ m → f m → f k := fun {k m} hkm ↦ by
      induction hkm with
      | refl => exact id
      | step _ ih => exact fun hm ↦ ih (hf _ hm)
    by_cases hall : ∀ n : ℕ, f n
    · exact ⟨WithScott.toScott ⊤,
        funext fun n ↦ propext ⟨fun _ ↦ hall n, fun _ ↦ ENat.natCast_lt_top n⟩⟩
    · classical
      have hex : ∃ n : ℕ, ¬ f n := not_forall.mp hall
      let m₀ := Nat.find hex
      refine ⟨WithScott.toScott (m₀ : ℕ∞), funext fun n ↦ propext ?_⟩
      rw [withScottENatToCube_apply, WithScott.ofScott_toScott]
      exact ⟨fun hlt ↦ by_contra (Nat.find_min hex (Nat.cast_lt.mp hlt)),
        fun hfn ↦ Nat.cast_lt.mpr (by_contra fun hge ↦
          Nat.find_spec hex (hdown (not_lt.mp hge) hfn))⟩

/-- `range withScottENatToCube` belongs to `IsSelivanovPi0 2` in `ℕ → Prop`. -/
theorem isSelivanovPi0_two_range_withScottENatToCube :
    IsSelivanovPi0 2 (range withScottENatToCube) :=
  range_withScottENatToCube ▸ IsSelivanovPi0.iInter_nat fun n ↦
    (continuous_Prop.mp (continuous_apply (n + 1))).isSelivanovPi0_two_himp
      (continuous_Prop.mp (continuous_apply n))

/-- `Topology.WithScott ℕ∞` (`ℕ∞` with the Scott topology) is quasi-Polish. -/
instance instIsQuasiPolishSpaceWithScottENat : IsQuasiPolishSpace (WithScott ℕ∞) :=
  IsQuasiPolishSpace.of_isEmbedding isEmbedding_withScottENatToCube
    (isSelivanovPi0_two_iff_isPi0Two.mp isSelivanovPi0_two_range_withScottENatToCube)

/-- Negative separation witness: `WithScott ℕ∞` is quasi-Polish (and `ℕ∞` with the order topology
is Polish), yet `WithScott ℕ∞` is not a `PolishSpace`. -/
theorem not_polishSpace_withScott_enat : ¬ PolishSpace (WithScott ℕ∞) := fun hpol ↦ by
  have _ : PolishSpace (WithScott ℕ∞) := hpol
  have hcl : IsClosed ({WithScott.toScott (⊤ : ℕ∞)} : Set (WithScott ℕ∞)) := isClosed_singleton
  have hlow := IsScott.isLowerSet_of_isClosed (α := WithScott ℕ∞) hcl
  have hle : WithScott.toScott (0 : ℕ∞) ≤ WithScott.toScott (⊤ : ℕ∞) :=
    OrderBot.bot_le (⊤ : ℕ∞)
  have h0_mem : WithScott.toScott (0 : ℕ∞) ∈ ({WithScott.toScott (⊤ : ℕ∞)} : Set (WithScott ℕ∞)) :=
    hlow hle (mem_singleton _)
  exact ENat.natCast_ne_top 0 (WithScott.toScott_inj.mp (mem_singleton_iff.mp h0_mem))

/-- If `q : E → X` is continuous between quasi-Polish spaces and `τX ≤ tX` is a finer quasi-Polish
topology on `X`, then `tE ⊓ induced q τX` is quasi-Polish on `E`. -/
theorem isQuasiPolishSpace_inf_induced {E X : Type*} [tE : TopologicalSpace E]
    [hE_qp : IsQuasiPolishSpace E] [tX : TopologicalSpace X] [hX_qp : IsQuasiPolishSpace X]
    {τX : TopologicalSpace X} (hτX_le : τX ≤ tX) (hτX_qp : @IsQuasiPolishSpace X τX)
    {q : E → X} (hq_cont : @Continuous E X tE tX q) :
    @IsQuasiPolishSpace E (tE ⊓ TopologicalSpace.induced q τX) := by
  let tProd : TopologicalSpace (E × X) := @instTopologicalSpaceProd E X tE τX
  have hProd_qp : @IsQuasiPolishSpace (E × X) tProd :=
    @instIsQuasiPolishSpaceProd E X tE τX hE_qp hτX_qp
  let g : E → E × X := fun e ↦ (e, q e)
  have hg_ind : @IsInducing E (E × X) (tE ⊓ TopologicalSpace.induced q τX) tProd g := by
    rw [@isInducing_iff E (E × X) (tE ⊓ TopologicalSpace.induced q τX) tProd g]
    have hp : tProd = TopologicalSpace.induced Prod.fst tE ⊓
        TopologicalSpace.induced Prod.snd τX := rfl
    rw [hp, induced_inf, induced_compose, induced_compose]
    exact congr_arg₂ (· ⊓ ·) (@induced_id E tE).symm rfl
  have hg_emb : @IsEmbedding E (E × X) (tE ⊓ TopologicalSpace.induced q τX) tProd g :=
    @IsEmbedding.mk E (E × X) (tE ⊓ TopologicalSpace.induced q τX) tProd g hg_ind
      fun _ _ h ↦ congr_arg Prod.fst h
  refine @IsQuasiPolishSpace.of_isEmbedding E (E × X) (tE ⊓ TopologicalSpace.induced q τX) tProd
    hProd_qp g hg_emb (@isSelivanovPi0_two_iff_isPi0Two _ tProd _ |>.mp ?_)
  have h_range : range g = (fun p : E × X ↦ (q p.1, p.2)) ⁻¹' diagonal X := by
    ext ⟨e, x⟩; simp [g]
  have h_cont_fst : @Continuous (E × X) X tProd tX (fun p ↦ q p.1) :=
    @Continuous.comp (E × X) E X tProd tE tX _ _ hq_cont (@continuous_fst E X tE τX)
  have h_cont_snd : @Continuous (E × X) X tProd tX (fun p ↦ p.2) :=
    @Continuous.comp (E × X) X X tProd τX tX _ _
      (@continuous_id_of_le X τX tX hτX_le) (@continuous_snd E X tE τX)
  exact h_range ▸ @IsSelivanovPi0.preimage (E × X) (X × X) tProd
    (@instTopologicalSpaceProd X X tX tX) (fun p ↦ (q p.1, p.2))
    (@Continuous.prodMk X X (E × X) tX tX tProd _ _ h_cont_fst h_cont_snd)
    2 (diagonal X) (@isSelivanovPi0_two_diagonal X tX
      (@IsQuasiPolishSpace.t0Space X tX hX_qp)
      (@IsQuasiPolishSpace.secondCountableTopology X tX hX_qp))

/-- If `B` is a topological basis of `(E, tE)` and `q '' b` is `τX`-open for every `b ∈ B`, then
`q : (E, tE ⊓ induced q τX) → (X, τX)` is an open map. -/
theorem isOpenMap_of_inf_induced {E X : Type*} [tE : TopologicalSpace E] {B : Set (Set E)}
    (hB : IsTopologicalBasis B) {τX : TopologicalSpace X} {q : E → X}
    (hq_open : ∀ b : B, @IsOpen X τX (q '' b.val)) :
    @IsOpenMap E X (tE ⊓ TopologicalSpace.induced q τX) τX q := by
  have h_gen : tE ⊓ TopologicalSpace.induced q τX =
      generateFrom ({u | @IsOpen E tE u} ∪ {u | ∃ v, @IsOpen X τX v ∧ q ⁻¹' v = u}) := by
    refine le_antisymm ?_ (le_inf (fun u hu ↦ .basic u (Or.inl hu))
      fun u hu ↦ .basic u (Or.inr hu))
    rw [le_generateFrom_iff_subset_isOpen]; rintro u (huo | ⟨v, hv, rfl⟩)
    · exact @inf_le_left (TopologicalSpace E) _ tE _ u huo
    · exact @inf_le_right (TopologicalSpace E) _ tE _ (q ⁻¹' v) ⟨v, hv, rfl⟩
  have h_basis : @IsTopologicalBasis E (tE ⊓ TopologicalSpace.induced q τX)
      {w | ∃ (b : B) (v : Set X), @IsOpen X τX v ∧ w = b.val ∩ q ⁻¹' v} := by
    refine @isTopologicalBasis_of_isOpen_of_nhds E (tE ⊓ TopologicalSpace.induced q τX) _
      (fun _ ⟨b, v, hv, hw⟩ ↦ hw ▸ @IsOpen.inter E (tE ⊓ TopologicalSpace.induced q τX)
        b.val (q ⁻¹' v) (@inf_le_left _ _ tE _ b.val (hB.isOpen b.property))
        (@inf_le_right _ _ tE _ _ ⟨v, hv, rfl⟩)) fun e U heU hU ↦ ?_
    rw [h_gen] at hU
    induction hU with
    | basic u hu =>
      rcases hu with hu_open | ⟨v, hv, rfl⟩
      · obtain ⟨b, hbB, heb, hb_sub⟩ := hB.exists_subset_of_mem_open heU hu_open
        exact ⟨b ∩ q ⁻¹' univ, ⟨⟨b, hbB⟩, univ, @isOpen_univ X τX, rfl⟩,
          ⟨heb, mem_univ _⟩, inter_subset_left.trans hb_sub⟩
      · obtain ⟨b, hbB, heb, _⟩ := hB.exists_subset_of_mem_open (mem_univ e) isOpen_univ
        exact ⟨b ∩ q ⁻¹' v, ⟨⟨b, hbB⟩, v, hv, rfl⟩, ⟨heb, heU⟩, inter_subset_right⟩
    | univ =>
      obtain ⟨b, hbB, heb, _⟩ := hB.exists_subset_of_mem_open (mem_univ e) isOpen_univ
      exact ⟨b ∩ q ⁻¹' univ, ⟨⟨b, hbB⟩, univ, @isOpen_univ X τX, rfl⟩, ⟨heb, mem_univ _⟩,
        subset_univ _⟩
    | inter _ _ _ _ ih₁ ih₂ =>
      obtain ⟨w₁, ⟨b₁, v₁, hv₁, rfl⟩, hew₁, hsub₁⟩ := ih₁ heU.1
      obtain ⟨w₂, ⟨b₂, v₂, hv₂, rfl⟩, hew₂, hsub₂⟩ := ih₂ heU.2
      have heb₁₂ : e ∈ b₁.val ∩ b₂.val := ⟨hew₁.1, hew₂.1⟩
      obtain ⟨b, hbB, heb, hb_sub⟩ := hB.exists_subset_of_mem_open heb₁₂
        ((hB.isOpen b₁.property).inter (hB.isOpen b₂.property))
      exact ⟨b ∩ q ⁻¹' (v₁ ∩ v₂), ⟨⟨b, hbB⟩, v₁ ∩ v₂, @IsOpen.inter X τX v₁ v₂ hv₁ hv₂, rfl⟩,
        ⟨heb, hew₁.2, hew₂.2⟩, fun z hz ↦
          ⟨hsub₁ ⟨(hb_sub hz.1).1, hz.2.1⟩, hsub₂ ⟨(hb_sub hz.1).2, hz.2.2⟩⟩⟩
    | sUnion S _ ih =>
      obtain ⟨u, huS, heu⟩ := mem_sUnion.mp heU
      obtain ⟨w, hw, hew, hsub⟩ := ih u huS heu
      exact ⟨w, hw, hew, hsub.trans (subset_sUnion_of_mem huS)⟩
  intro U hU
  obtain ⟨S, hS_sub, rfl⟩ :=
    @IsTopologicalBasis.open_eq_sUnion E (tE ⊓ TopologicalSpace.induced q τX) _ h_basis U hU
  rw [image_sUnion]; refine @isOpen_sUnion X τX _ ?_
  rintro _ ⟨w, hwS, rfl⟩; obtain ⟨b, v, hv, rfl⟩ := hS_sub hwS
  rw [image_inter_preimage]; exact @IsOpen.inter X τX (q '' b.val) v (hq_open b) hv

/-- **Borel measurable section theorem**: if `q : E → X` is a continuous surjection between
quasi-Polish spaces and `b : ι → Set E` (`[Countable ι]`) is a topological basis of `E` such that
`q '' b i` is Borel measurable in `X` for every `i`, then `q` admits a Borel measurable section
`s : X → E`. -/
theorem exists_borel_section_of_isTopologicalBasis_measurableSet_image {E X ι : Type*}
    [tE : TopologicalSpace E] [hE_qp : IsQuasiPolishSpace E]
    [tX : TopologicalSpace X] [hX_qp : IsQuasiPolishSpace X] [Countable ι]
    {b : ι → Set E} (hb : IsTopologicalBasis (range b))
    {q : E → X} (hq_cont : Continuous q) (hq_surj : Surjective q)
    (hq_meas : ∀ i : ι, @MeasurableSet X (borel X) (q '' b i)) :
    ∃ s : X → E, @Measurable X E (borel X) (borel E) s ∧ RightInverse s q := by
  have h1 := exists_le_isQuasiPolishSpace_isOpen_of_measurableSet (fun i : ι ↦ q '' b i) hq_meas
  have h2 :=
    @exists_le_isQuasiPolishSpace_isTopologicalBasis_isClopen X h1.choose h1.choose_spec.2.1
  have hτ₂_le : h2.choose ≤ tX := h2.choose_spec.1.trans h1.choose_spec.1
  have hτ₂_qp : @IsQuasiPolishSpace X h2.choose := h2.choose_spec.2.1
  have hτ₂_clopen : @IsTopologicalBasis X h2.choose {W : Set X | @IsClopen X h2.choose W} :=
    h2.choose_spec.2.2.1
  have hτ₂_borel : @borel X h2.choose = @borel X tX :=
    h2.choose_spec.2.2.2.trans h1.choose_spec.2.2.2
  have hE'_qp : @IsQuasiPolishSpace E (tE ⊓ TopologicalSpace.induced q h2.choose) :=
    @isQuasiPolishSpace_inf_induced E X tE hE_qp tX hX_qp h2.choose hτ₂_le hτ₂_qp q hq_cont
  have hq_cont' : @Continuous E X (tE ⊓ TopologicalSpace.induced q h2.choose) h2.choose q :=
    (@continuous_iff_le_induced E X q (tE ⊓ TopologicalSpace.induced q h2.choose) h2.choose).mpr
      inf_le_right
  have hq_open' : @IsOpenMap E X (tE ⊓ TopologicalSpace.induced q h2.choose) h2.choose q :=
    isOpenMap_of_inf_induced hb
      (by rintro ⟨_, i, rfl⟩; exact h2.choose_spec.1 _ (h1.choose_spec.2.2.1 i))
  obtain ⟨s, hs_cont, hs_right⟩ :=
    @exists_continuous_section_of_isOpenMap_surjective E X
      (tE ⊓ TopologicalSpace.induced q h2.choose) h2.choose hE'_qp
      (@IsQuasiPolishSpace.t0Space X h2.choose hτ₂_qp)
      (@IsQuasiPolishSpace.secondCountableTopology X h2.choose hτ₂_qp)
      hτ₂_clopen q hq_cont' hq_open' hq_surj
  have hs_cont_tE : @Continuous X E h2.choose tE s :=
    @Continuous.comp X E E h2.choose (tE ⊓ TopologicalSpace.induced q h2.choose) tE _ _
      (@continuous_id_of_le E (tE ⊓ TopologicalSpace.induced q h2.choose) tE inf_le_left) hs_cont
  have hs_meas : @Measurable X E (@borel X h2.choose) (@borel E tE) s :=
    @measurable_generateFrom X E (@borel X h2.choose) {u : Set E | @IsOpen E tE u} s fun u hu ↦
      MeasurableSpace.measurableSet_generateFrom
        (@Continuous.isOpen_preimage X E h2.choose tE s hs_cont_tE u hu)
  exact ⟨s, hτ₂_borel ▸ hs_meas, hs_right⟩

/-- Non-vacuity witness on `[Nontrivial]` `WithScott ℕ∞`: `Prod.fst : WithScott ℕ∞ × Prop →
WithScott ℕ∞` admits a Borel measurable section via
`exists_borel_section_of_isTopologicalBasis_measurableSet_image`. -/
theorem exists_borel_section_fst_enat_scott :
    ∃ s : WithScott ℕ∞ → WithScott ℕ∞ × Prop,
      @Measurable (WithScott ℕ∞) (WithScott ℕ∞ × Prop)
        (borel (WithScott ℕ∞)) (borel (WithScott ℕ∞ × Prop)) s ∧
      RightInverse s (Prod.fst : WithScott ℕ∞ × Prop → WithScott ℕ∞) := by
  obtain ⟨b, _, hb_open, hb⟩ := exists_nat_open_basis_zero_univ (WithScott ℕ∞ × Prop)
  exact exists_borel_section_of_isTopologicalBasis_measurableSet_image hb
    continuous_fst Prod.fst_surjective fun i ↦
      MeasurableSpace.measurableSet_generateFrom (isOpenMap_fst _ (hb_open i))

end ENatScottAndBorelSections

end Descriptive
