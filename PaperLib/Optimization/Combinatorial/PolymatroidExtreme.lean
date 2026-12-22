module

public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Extreme Points of Extended Polymatroids

Characterization of the extreme points of `extendedPolymatroid f` for a normalized submodular
set function `f : Finset E → ℝ` (`f ∅ = 0`):

* **Greedy extreme points**: every greedy vector `greedyVec f σ` belongs to
  `Set.extremePoints ℝ (extendedPolymatroid f)` (`greedyVec_mem_extremePoints_extendedPolymatroid`).
* **Base polyhedron containment**: every extreme point of `extendedPolymatroid f` belongs to
  `basePolyhedron f` (`mem_basePolyhedron_of_mem_extremePoints_extendedPolymatroid`).
* **Exact extreme-point characterization**: `π ∈ Set.extremePoints ℝ (extendedPolymatroid f)` if
  and only if `π = greedyVec f σ` for some enumeration `σ : Fin (Fintype.card E) ≃ E`
  (`mem_extremePoints_extendedPolymatroid_iff_exists_greedyVec`), forming a finite nonempty set
  (`finite_extremePoints_extendedPolymatroid`, `nonempty_extremePoints_extendedPolymatroid`).
* **Non-vacuity witness**: explicit evaluation of
  `Set.extremePoints ℝ (extendedPolymatroid f) = {(1, 0), (0, 1)}` for the rank-`1` uniform cap
  function on `Fin 2` (`exists_extremePoints_extendedPolymatroid_fin_two`).

## Main declarations

* `Optimization.Combinatorial.greedyVec_mem_extremePoints_extendedPolymatroid`,
  `Optimization.Combinatorial.mem_basePolyhedron_of_mem_extremePoints_extendedPolymatroid`,
  `Optimization.Combinatorial.mem_extremePoints_extendedPolymatroid_iff_exists_greedyVec`,
  `Optimization.Combinatorial.extremePoints_extendedPolymatroid_eq_range_greedyVec`,
  `Optimization.Combinatorial.finite_extremePoints_extendedPolymatroid`,
  `Optimization.Combinatorial.nonempty_extremePoints_extendedPolymatroid`,
  `Optimization.Combinatorial.exists_extremePoints_extendedPolymatroid_fin_two`.

## References

* Soumya Ranjan Pathy, Hamed Rahimian, *An Intersection Cutting Plane Algorithm for
  Chance-Constrained Programs with Finite Support*, arXiv:2609.33946 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Optimization.Combinatorial

section ExtremePoints

private noncomputable def negFinsetSumDual {E : Type*} (S : Finset E) : Module.Dual ℝ (E → ℝ) where
  toFun x := -∑ e ∈ S, x e
  map_add' x y := by simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg,
    RingHom.id_apply]

private lemma extendedPolymatroid_eq_tauCeti_polyhedron {E : Type*} (f : Finset E → ℝ) :
    extendedPolymatroid f = TauCeti.polyhedron negFinsetSumDual (fun S ↦ -f S) := by
  ext x
  simp only [mem_extendedPolymatroid_iff, TauCeti.mem_polyhedron, negFinsetSumDual,
    LinearMap.coe_mk, AddHom.coe_mk, neg_le_neg_iff]

private lemma mem_activeSet_negFinsetSumDual_iff {E : Type*} {f : Finset E → ℝ} {π : E → ℝ}
    {S : Finset E} :
    S ∈ TauCeti.activeSet negFinsetSumDual (fun T ↦ -f T) π ↔ IsTightSet f π S := by
  simp [TauCeti.mem_activeSet, negFinsetSumDual, isTightSet_iff]

private lemma mem_extendedPolymatroid_and_forall_tight_sum_eq_zero {E : Type*} [Finite E]
    {f : Finset E → ℝ} {π : E → ℝ} (hπ : π ∈ Set.extremePoints ℝ (extendedPolymatroid f)) :
    π ∈ extendedPolymatroid f ∧
      ∀ w : E → ℝ, (∀ S : Finset E, IsTightSet f π S → ∑ e ∈ S, w e = 0) → w = 0 := by
  have := Fintype.ofFinite E
  rw [extendedPolymatroid_eq_tauCeti_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff] at hπ
  refine ⟨(extendedPolymatroid_eq_tauCeti_polyhedron f).symm ▸ hπ.1, fun w hw ↦ hπ.2 w ?_⟩
  intro S hS
  rw [mem_activeSet_negFinsetSumDual_iff] at hS
  simp [negFinsetSumDual, hw S hS]

/-- Every greedy vector `greedyVec f σ` is an extreme point of `extendedPolymatroid f` whenever
`f ∅ = 0` and `f` is submodular. -/
theorem greedyVec_mem_extremePoints_extendedPolymatroid {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {n : ℕ} (σ : Fin n ≃ E) :
    greedyVec f σ ∈ Set.extremePoints ℝ (extendedPolymatroid f) := by
  rw [mem_extremePoints_iff_left]
  refine ⟨greedyVec_mem_extendedPolymatroid h0 hf σ, fun π₁ hπ₁ π₂ hπ₂ hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have htight : ∀ k : Fin (n + 1), ∑ e ∈ chainPrefix σ k, π₁ e = f (chainPrefix σ k) := fun k ↦ by
    set P := chainPrefix σ k
    have hsum1 : ∑ e ∈ P, π₁ e ≤ f P := (mem_extendedPolymatroid_iff.mp hπ₁) P
    have hsum2 : ∑ e ∈ P, π₂ e ≤ f P := (mem_extendedPolymatroid_iff.mp hπ₂) P
    have hsum_eq : a * (∑ e ∈ P, π₁ e) + b * (∑ e ∈ P, π₂ e) = f P := by
      calc
        a * (∑ e ∈ P, π₁ e) + b * (∑ e ∈ P, π₂ e) =
            ∑ e ∈ P, (a • π₁ + b • π₂) e := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        _ = ∑ e ∈ P, greedyVec f σ e := by rw [hcomb]
        _ = f P := sum_greedyVec_chainPrefix_of_map_empty h0 σ k
    have ha_nn : 0 ≤ a * (f P - ∑ e ∈ P, π₁ e) := mul_nonneg ha.le (sub_nonneg.mpr hsum1)
    have hb_nn : 0 ≤ b * (f P - ∑ e ∈ P, π₂ e) := mul_nonneg hb.le (sub_nonneg.mpr hsum2)
    have hmul : a * (f P - ∑ e ∈ P, π₁ e) = 0 := by
      have hbal : a * (f P - ∑ e ∈ P, π₁ e) + b * (f P - ∑ e ∈ P, π₂ e) = 0 := by
        linear_combination -hsum_eq + f P * hab
      linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left ha.ne']
  ext e
  set i : Fin n := σ.symm e
  have he : e = σ i := (σ.apply_symm_apply e).symm
  have hdiff : π₁ (σ i) =
      (∑ x ∈ chainPrefix σ i.succ, π₁ x) - ∑ x ∈ chainPrefix σ i.castSucc, π₁ x := by
    rw [chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i), add_sub_cancel_right]
  rw [he, hdiff, htight i.succ, htight i.castSucc, greedyVec_sigma]

/-- Every extreme point of `extendedPolymatroid f` belongs to `basePolyhedron f` when `f ∅ = 0`
and `f` is submodular. -/
theorem mem_basePolyhedron_of_mem_extremePoints_extendedPolymatroid {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {π : E → ℝ}
    (hπ : π ∈ Set.extremePoints ℝ (extendedPolymatroid f)) : π ∈ basePolyhedron f := by
  classical
  obtain ⟨hπ_mem, hker⟩ := mem_extendedPolymatroid_and_forall_tight_sum_eq_zero hπ
  let 𝒯 : Finset (Finset E) := Finset.univ.filter fun S ↦ IsTightSet f π S
  let U : Finset E := 𝒯.biUnion id
  have hU_tight : IsTightSet f π U :=
    isTightSet_biUnion h0 hf hπ_mem 𝒯 id fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hU_univ : U = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro e
    by_contra heU
    have hw : (Pi.single e (1 : ℝ) : E → ℝ) = 0 := by
      refine hker (Pi.single e (1 : ℝ)) fun S hS ↦ ?_
      have hSU : S ⊆ U :=
        Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
      have heS : e ∉ S := fun hmem ↦ heU (hSU hmem)
      exact Finset.sum_eq_zero fun x hx ↦ by
        have hne : x ≠ e := fun hxe ↦ heS (hxe ▸ hx)
        simp [hne]
    have h1 : (Pi.single e (1 : ℝ) : E → ℝ) e = (0 : E → ℝ) e := congrFun hw e
    simp at h1
  exact mem_basePolyhedron_iff.mpr ⟨hπ_mem, isTightSet_iff.mp (hU_univ ▸ hU_tight)⟩

private lemma exists_insert_isTightSet_of_ne_univ {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) {π : E → ℝ}
    (hπ_mem : π ∈ extendedPolymatroid f)
    (hker : ∀ w : E → ℝ, (∀ S : Finset E, IsTightSet f π S → ∑ e ∈ S, w e = 0) → w = 0)
    (h_univ : IsTightSet f π Finset.univ) {A : Finset E} (hA : IsTightSet f π A)
    (hAne : A ≠ Finset.univ) : ∃ e ∉ A, IsTightSet f π (insert e A) := by
  classical
  let 𝒞 : Finset (Finset E) := Finset.univ.filter fun B ↦ IsTightSet f π B ∧ A ⊂ B
  have h𝒞_univ : Finset.univ ∈ 𝒞 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_univ, Finset.ssubset_univ_iff.mpr hAne⟩
  obtain ⟨B, hB_mem, hB_min⟩ := Finset.exists_min_image 𝒞 Finset.card ⟨Finset.univ, h𝒞_univ⟩
  obtain ⟨hB_tight, hAB⟩ := (Finset.mem_filter.mp hB_mem).2
  have hBA_nonempty : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hAB.not_subset
  have hBA_le : (B \ A).card ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < (B \ A).card := Nat.lt_of_not_ge hgt
    obtain ⟨u, huBA, v, hvBA, huv⟩ := Finset.one_lt_card.mp h1lt
    have huB : u ∈ B := (Finset.mem_sdiff.mp huBA).1
    have huA : u ∉ A := (Finset.mem_sdiff.mp huBA).2
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hvBA).1
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hvBA).2
    let w : E → ℝ := Pi.single u 1 - Pi.single v 1
    have hw0 : w = 0 := by
      refine hker w fun T hT ↦ ?_
      let T' : Finset E := A ∪ (T ∩ B)
      have hT'_tight : IsTightSet f π T' :=
        hA.union hf hπ_mem (hT.inter hf hπ_mem hB_tight)
      have hAT' : A ⊆ T' := Finset.subset_union_left
      have hT'B : T' ⊆ B := Finset.union_subset hAB.subset Finset.inter_subset_right
      by_cases hT'A : T' = A
      · have hTB_sub_A : T ∩ B ⊆ A := hT'A ▸ Finset.subset_union_right
        have huT : u ∉ T := fun huT ↦ huA (hTB_sub_A (Finset.mem_inter.mpr ⟨huT, huB⟩))
        have hvT : v ∉ T := fun hvT ↦ hvA (hTB_sub_A (Finset.mem_inter.mpr ⟨hvT, hvB⟩))
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxu : x ≠ u := fun h ↦ huT (h ▸ hx)
        have hxv : x ≠ v := fun h ↦ hvT (h ▸ hx)
        simp [w, hxu, hxv]
      · have hT'_in : T' ∈ 𝒞 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'_tight,
            Finset.ssubset_iff_subset_ne.mpr ⟨hAT', Ne.symm hT'A⟩⟩
        have hT'_eq : T' = B := Finset.eq_of_subset_of_card_le hT'B (hB_min T' hT'_in)
        have huT : u ∈ T := by
          have huT' : u ∈ T' := hT'_eq.symm ▸ huB
          dsimp only [T'] at huT'
          exact (Finset.mem_inter.mp ((Finset.mem_union.mp huT').resolve_left huA)).1
        have hvT : v ∈ T := by
          have hvT' : v ∈ T' := hT'_eq.symm ▸ hvB
          dsimp only [T'] at hvT'
          exact (Finset.mem_inter.mp ((Finset.mem_union.mp hvT').resolve_left hvA)).1
        have hw_sum : ∑ x ∈ T, w x =
            (∑ x ∈ T, Pi.single u (1 : ℝ) x) - ∑ x ∈ T, Pi.single v (1 : ℝ) x := by
          simp only [w, Pi.sub_apply, Finset.sum_sub_distrib]
        rw [hw_sum]
        simp_rw [Pi.single_apply, Finset.sum_ite_eq', ite_eq_left huT, ite_eq_left hvT, sub_self]
    have hwu : w u = (0 : E → ℝ) u := congrFun hw0 u
    simp [w, huv] at hwu
  have hBA_card : (B \ A).card = 1 :=
    le_antisymm hBA_le (Finset.one_le_card.mpr hBA_nonempty)
  obtain ⟨e, he_sdiff⟩ := Finset.card_eq_one.mp hBA_card
  have heBA : e ∈ B \ A := he_sdiff ▸ Finset.mem_singleton_self e
  have heA : e ∉ A := (Finset.mem_sdiff.mp heBA).2
  have hB_eq : insert e A = B := by
    rw [← Finset.singleton_union, ← he_sdiff, Finset.sdiff_union_of_subset hAB.subset]
  exact ⟨e, heA, hB_eq ▸ hB_tight⟩

/-- A vector `π : E → ℝ` is an extreme point of `extendedPolymatroid f` if and only if
`π = greedyVec f σ` for some enumeration `σ : Fin (Fintype.card E) ≃ E`. -/
theorem mem_extremePoints_extendedPolymatroid_iff_exists_greedyVec {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f)
    {π : E → ℝ} :
    π ∈ Set.extremePoints ℝ (extendedPolymatroid f) ↔
      ∃ σ : Fin (Fintype.card E) ≃ E, π = greedyVec f σ := by
  classical
  refine ⟨fun hπ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ greedyVec_mem_extremePoints_extendedPolymatroid h0 hf σ⟩
  obtain ⟨hπ_mem, hker⟩ := mem_extendedPolymatroid_and_forall_tight_sum_eq_zero hπ
  have h_univ : IsTightSet f π Finset.univ :=
    isTightSet_univ_of_mem_basePolyhedron
      (mem_basePolyhedron_of_mem_extremePoints_extendedPolymatroid h0 hf hπ)
  let step : Finset E → Finset E := fun A ↦
    if h : IsTightSet f π A ∧ A ≠ Finset.univ then
      insert (exists_insert_isTightSet_of_ne_univ hf hπ_mem hker h_univ h.1 h.2).choose A
    else A
  let S : ℕ → Finset E := fun k ↦ Nat.rec ∅ (fun _ prev ↦ step prev) k
  have hS_inv : ∀ k : ℕ, k ≤ Fintype.card E → IsTightSet f π (S k) ∧ (S k).card = k := fun k ↦ by
    induction k with
    | zero => intro _; exact ⟨isTightSet_empty_of_map_empty h0 π, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hk_tight, hk_card⟩ := ih (Nat.le_of_succ_le hk)
      have hk_ne : S k ≠ Finset.univ := fun heq ↦ by
        have hcard : (S k).card = Fintype.card E := by rw [heq, Finset.card_univ]
        omega
      have hcond : IsTightSet f π (S k) ∧ S k ≠ Finset.univ := ⟨hk_tight, hk_ne⟩
      let ex := exists_insert_isTightSet_of_ne_univ hf hπ_mem hker h_univ hk_tight hk_ne
      have hstep : S (k + 1) = insert ex.choose (S k) := by
        change step (S k) = _
        simp only [step, dite_eq_left hcond]
      refine ⟨hstep ▸ ex.choose_spec.2, ?_⟩
      rw [hstep, Finset.card_insert_of_notMem ex.choose_spec.1, hk_card]
  have hS_ne : ∀ i : Fin (Fintype.card E), S i.val ≠ Finset.univ := fun i heq ↦ by
    have hcard : (S i.val).card = Fintype.card E := by rw [heq, Finset.card_univ]
    exact (i.isLt).ne ((hS_inv i.val i.isLt.le).2.symm.trans hcard)
  let elem : Fin (Fintype.card E) → E := fun i ↦
    (exists_insert_isTightSet_of_ne_univ hf hπ_mem hker h_univ
      (hS_inv i.val i.isLt.le).1 (hS_ne i)).choose
  have helem_notMem : ∀ i : Fin (Fintype.card E), elem i ∉ S i.val := fun i ↦
    (exists_insert_isTightSet_of_ne_univ hf hπ_mem hker h_univ
      (hS_inv i.val i.isLt.le).1 (hS_ne i)).choose_spec.1
  have hS_succ : ∀ i : Fin (Fintype.card E), S (i.val + 1) = insert (elem i) (S i.val) := fun i ↦ by
    have hcond : IsTightSet f π (S i.val) ∧ S i.val ≠ Finset.univ :=
      ⟨(hS_inv i.val i.isLt.le).1, hS_ne i⟩
    change step (S i.val) = _
    simp only [step, dite_eq_left hcond]
    rfl
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S a ⊆ S b := fun {a b} hab ↦ by
    induction hab with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih =>
      refine ih.trans ?_
      change S m ⊆ step (S m)
      dsimp only [step]
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
  have helem_inj : Function.Injective elem := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : elem i ∈ S j.val :=
        hS_mono (Nat.succ_le_of_lt hlt) (hS_succ i ▸ Finset.mem_insert_self _ _)
      exact helem_notMem j (hij ▸ hmem)
    · have hmem : elem j ∈ S i.val :=
        hS_mono (Nat.succ_le_of_lt hlt) (hS_succ j ▸ Finset.mem_insert_self _ _)
      exact helem_notMem i (hij.symm ▸ hmem)
  let σ : Fin (Fintype.card E) ≃ E :=
    Equiv.ofBijective elem ((Fintype.bijective_iff_injective_and_card elem).mpr
      ⟨helem_inj, Fintype.card_fin _⟩)
  have hpref_eq : ∀ k : Fin (Fintype.card E + 1), chainPrefix σ k = S k.val := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp [S]
    | succ i ih =>
      rw [chainPrefix_succ, ih, Fin.val_succ, hS_succ i]
      rfl
  refine ⟨σ, ?_⟩
  ext e
  set i : Fin (Fintype.card E) := σ.symm e
  have he : e = σ i := (σ.apply_symm_apply e).symm
  have htight_succ : ∑ x ∈ chainPrefix σ i.succ, π x = f (chainPrefix σ i.succ) := by
    rw [hpref_eq i.succ]
    exact isTightSet_iff.mp (hS_inv i.succ.val (Nat.le_of_lt_succ i.succ.isLt)).1
  have htight_cast : ∑ x ∈ chainPrefix σ i.castSucc, π x = f (chainPrefix σ i.castSucc) := by
    rw [hpref_eq i.castSucc]
    exact isTightSet_iff.mp (hS_inv i.castSucc.val (Nat.le_of_lt_succ i.castSucc.isLt)).1
  have hdiff : π (σ i) =
      (∑ x ∈ chainPrefix σ i.succ, π x) - ∑ x ∈ chainPrefix σ i.castSucc, π x := by
    rw [chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i), add_sub_cancel_right]
  rw [he, hdiff, htight_succ, htight_cast, greedyVec_sigma]

/-- For a normalized submodular function `f`, `Set.extremePoints ℝ (extendedPolymatroid f)` equals
the range of `greedyVec f` over all enumerations `Fin (Fintype.card E) ≃ E`. -/
theorem extremePoints_extendedPolymatroid_eq_range_greedyVec {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    Set.extremePoints ℝ (extendedPolymatroid f) =
      Set.range (fun σ : Fin (Fintype.card E) ≃ E ↦ greedyVec f σ) := by
  ext π
  simp only [Set.mem_range, mem_extremePoints_extendedPolymatroid_iff_exists_greedyVec h0 hf,
    eq_comm]

/-- The set of extreme points of `extendedPolymatroid f` is finite when `f ∅ = 0` and `f` is
submodular on a finite ground type. -/
theorem finite_extremePoints_extendedPolymatroid {E : Type*} [Finite E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    (Set.extremePoints ℝ (extendedPolymatroid f)).Finite := by
  have := Fintype.ofFinite E
  rw [extremePoints_extendedPolymatroid_eq_range_greedyVec h0 hf]
  exact Set.finite_range _

/-- The set of extreme points of `extendedPolymatroid f` is nonempty when `f ∅ = 0` and `f` is
submodular on a finite ground type. -/
theorem nonempty_extremePoints_extendedPolymatroid {E : Type*} [Finite E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    (Set.extremePoints ℝ (extendedPolymatroid f)).Nonempty := by
  have := Fintype.ofFinite E
  exact ⟨greedyVec f (Fintype.equivFin E).symm,
    greedyVec_mem_extremePoints_extendedPolymatroid h0 hf _⟩

end ExtremePoints

section Witnesses

private lemma greedyVec_uniformCapOne_refl :
    greedyVec (fun S : Finset (Fin 2) ↦ (uniformCapOneFinTwo S : ℝ)) (Equiv.refl (Fin 2)) =
      ![1, 0] := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (uniformCapOneFinTwo S : ℝ)
  ext i
  fin_cases i
  · have hg := greedyVec_sigma f (Equiv.refl (Fin 2)) 0
    have hp1 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).succ = {0} := by decide
    have hp0 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).castSucc = ∅ := by decide
    simp only [Equiv.refl_apply, hp1, hp0] at hg
    simpa [f, uniformCapOneFinTwo_apply] using hg
  · have hg := greedyVec_sigma f (Equiv.refl (Fin 2)) 1
    have hp2 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).succ = {0, 1} := by decide
    have hp1 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).castSucc = {0} := by decide
    simp only [Equiv.refl_apply, hp2, hp1] at hg
    simpa [f, uniformCapOneFinTwo_apply] using hg

private lemma greedyVec_uniformCapOne_swap :
    greedyVec (fun S : Finset (Fin 2) ↦ (uniformCapOneFinTwo S : ℝ)) (Equiv.swap 0 1) =
      ![0, 1] := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (uniformCapOneFinTwo S : ℝ)
  ext i
  fin_cases i
  · have hg := greedyVec_sigma f (Equiv.swap 0 1) 1
    have hsw : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
    have hp2 : chainPrefix (Equiv.swap 0 1) (1 : Fin 2).succ = {0, 1} := by decide
    have hp1 : chainPrefix (Equiv.swap 0 1) (1 : Fin 2).castSucc = {1} := by decide
    rw [hsw, hp2, hp1] at hg
    simpa [f, uniformCapOneFinTwo_apply] using hg
  · have hg := greedyVec_sigma f (Equiv.swap 0 1) 0
    have hsw : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
    have hp1 : chainPrefix (Equiv.swap 0 1) (0 : Fin 2).succ = {1} := by decide
    have hp0 : chainPrefix (Equiv.swap 0 1) (0 : Fin 2).castSucc = ∅ := by decide
    rw [hsw, hp1, hp0] at hg
    simpa [f, uniformCapOneFinTwo_apply] using hg

private lemma equiv_fin_two_cases (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
  rcases h0 with h0 | h0
  · left
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact h0
    · have hne : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
      exact h1.resolve_left hne
  · right
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact h0
    · have hne : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
      exact h1.resolve_right hne

/-- Concrete witness on `Fin 2`: the rank-`1` cap function `S ↦ min (S.card : ℝ) 1` satisfies
`f ∅ = 0` and `TauCeti.IsSubmodular f`, and `Set.extremePoints ℝ (extendedPolymatroid f)` equals
`{![1, 0], ![0, 1]}`. -/
theorem exists_extremePoints_extendedPolymatroid_fin_two :
    ∃ f : Finset (Fin 2) → ℝ, f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      Set.extremePoints ℝ (extendedPolymatroid f) = {![(1 : ℝ), 0], ![(0 : ℝ), 1]} := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (uniformCapOneFinTwo S : ℝ)
  have h0 : f ∅ = 0 := by simp [f]
  have hf : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    dsimp only [f]
    exact_mod_cast isPolymatroidFn_uniformCapOneFinTwo.submodular.apply S T
  refine ⟨f, h0, hf, ?_⟩
  rw [extremePoints_extendedPolymatroid_eq_range_greedyVec h0 hf]
  ext π
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    rcases equiv_fin_two_cases σ with rfl | rfl
    · exact Or.inl greedyVec_uniformCapOne_refl
    · exact Or.inr greedyVec_uniformCapOne_swap
  · rintro (rfl | rfl)
    · exact ⟨Equiv.refl (Fin 2), greedyVec_uniformCapOne_refl⟩
    · exact ⟨Equiv.swap 0 1, greedyVec_uniformCapOne_swap⟩

end Witnesses

end Optimization.Combinatorial
