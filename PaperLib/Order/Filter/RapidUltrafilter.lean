module

public import PaperLib.Order.Filter.ModFiniteTukey
public import PaperLib.Order.Filter.PuritzSky
public import Mathlib.Data.Nat.Nth

/-!
# $p$-Point, $q$-Point, Selective, and Rapid Ultrafilters on $\mathbb{N}$ and Miller's Theorem

Finite partitions of $\mathbb{N}$ (`Filter.IsFiniteNatPartition`) and the hierarchy of $p$-point
(`Ultrafilter.IsPPoint`), $q$-point (`Ultrafilter.IsQPoint`), selective (`Ultrafilter.IsSelective`),
and rapid (`Ultrafilter.IsRapid`) ultrafilters on $\mathbb{N}$: Puritz sky, countable
pseudointersection, and selector characterizations, Rudin–Keisler laws, Fubini product obstructions,
Miller's product theorem, $\mathrm{ZFC}$ non-rapid ultrafilters, and Continuum Hypothesis existence.

## Main declarations
- `Filter.IsFiniteNatPartition`, `Ultrafilter.IsPPoint`, `Ultrafilter.IsQPoint`,
  `Ultrafilter.IsSelective`, `Ultrafilter.IsRapid`.
- `Ultrafilter.isPPoint_iff_two_skies`, `Ultrafilter.isPPoint_iff_pseudointersection`,
  `Ultrafilter.isPPoint_iff_isFree_and_hasCountablePseudointersections`,
  `Ultrafilter.IsPPoint.tukeyLt_modFinite_revInclusion`,
  `Ultrafilter.forall_isModFiniteTukeyTop_iff_forall_isTukeyTop_and_not_isPPoint`.
- `Ultrafilter.isQPoint_iff_forall_finite_partition_selector`,
  `Ultrafilter.isSelective_iff_isPPoint_and_isQPoint`,
  `Ultrafilter.IsSelective.rudinKeislerMinimal`,
  `Ultrafilter.isRapid_iff_forall_exists_ncard_inter_Iio_le`,
  `Ultrafilter.isRapid_iff_forall_finite_partition_ncard_le`,
  `Ultrafilter.IsRapid.map_of_isAlmostInjMod`, `Ultrafilter.IsRapid.of_equiv_fubiniProd_right`,
  `Ultrafilter.exists_le_cofinite_and_not_isRapid`,
  `Ultrafilter.exists_isSelective_of_continuum_eq_aleph_one`.
-/

@[expose] public section

section RapidUltrafilter

namespace Filter

/-- A family $I : \mathbb{N} \to \mathcal{P}(\mathbb{N})$ is a *partition of $\mathbb{N}$ into
finite pieces* if every $I_n$ is finite, pairwise disjoint, and $\bigcup_n I_n = \mathbb{N}$. -/
def IsFiniteNatPartition (I : ℕ → Set ℕ) : Prop :=
  (∀ n : ℕ, (I n).Finite) ∧ Pairwise (fun m n : ℕ ↦ Disjoint (I m) (I n)) ∧
    (⋃ n : ℕ, I n) = Set.univ

/-- Definitional unfolding of `Filter.IsFiniteNatPartition`. -/
lemma isFiniteNatPartition_def (I : ℕ → Set ℕ) :
    IsFiniteNatPartition I = ((∀ n : ℕ, (I n).Finite) ∧
      Pairwise (fun m n : ℕ ↦ Disjoint (I m) (I n)) ∧ (⋃ n : ℕ, I n) = Set.univ) := rfl

/-- Logical equivalence unfolding `Filter.IsFiniteNatPartition`. -/
@[simp, grind =]
lemma isFiniteNatPartition_iff {I : ℕ → Set ℕ} : IsFiniteNatPartition I ↔ (∀ n : ℕ, (I n).Finite) ∧
      Pairwise (fun m n : ℕ ↦ Disjoint (I m) (I n)) ∧ (⋃ n : ℕ, I n) = Set.univ := Iff.rfl

/-- Positive non-vacuity witness for `Filter.IsFiniteNatPartition`: $n \mapsto \{n\}$. -/
theorem isFiniteNatPartition_singleton : IsFiniteNatPartition (fun n : ℕ ↦ ({n} : Set ℕ)) :=
  ⟨Set.finite_singleton, fun _ _ hmn ↦ by simp [hmn], by ext x; simp⟩

/-- Negative non-tautology witness for `Filter.IsFiniteNatPartition`: $n \mapsto \mathbb{N}$. -/
theorem not_isFiniteNatPartition_const_univ :
    ¬ IsFiniteNatPartition (fun _ : ℕ ↦ (Set.univ : Set ℕ)) := fun h ↦ Set.infinite_univ (h.1 0)

end Filter

namespace Ultrafilter

open Cardinal Order PaperLib.Order
private lemma compl_mem_of_finite {U : Ultrafilter ℕ}
    (hcof : (U : Filter ℕ) ≤ Filter.cofinite) {S : Set ℕ} (hS : S.Finite) : Sᶜ ∈ U :=
  hcof (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hS))

private lemma infinite_of_mem_of_le_cofinite {U : Ultrafilter ℕ}
    (hcof : (U : Filter ℕ) ≤ Filter.cofinite) {X : Set ℕ} (hX : X ∈ U) : X.Infinite :=
  fun hfin ↦ U.empty_notMem (Set.inter_compl_self X ▸
    Filter.inter_mem hX (compl_mem_of_finite hcof hfin))

private lemma image_mem_map {α β : Type*} {V : Ultrafilter α} (π : α → β) {Y : Set α}
    (hY : Y ∈ V) : π '' Y ∈ V.map π :=
  Ultrafilter.mem_map.mpr (Filter.mem_of_superset hY (Set.subset_preimage_image π Y))

/-- An ultrafilter $U$ on $\mathbb{N}$ is a *$p$-point* if $U$ refines `Filter.cofinite` and every
$g : \mathbb{N} \to \mathbb{N}$ is either bounded or almost injective modulo $U$. -/
def IsPPoint (U : Ultrafilter ℕ) : Prop := (U : Filter ℕ) ≤ Filter.cofinite ∧
    ∀ g : ℕ → ℕ, (U : Filter ℕ).IsBoundedMod g ∨ (U : Filter ℕ).IsAlmostInjMod g

/-- Definitional unfolding of `Ultrafilter.IsPPoint`. -/
lemma isPPoint_def (U : Ultrafilter ℕ) : U.IsPPoint = ((U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsBoundedMod g ∨ (U : Filter ℕ).IsAlmostInjMod g) := rfl

/-- Logical equivalence unfolding `Ultrafilter.IsPPoint`. -/
@[simp, grind =]
lemma isPPoint_iff {U : Ultrafilter ℕ} : U.IsPPoint ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsBoundedMod g ∨ (U : Filter ℕ).IsAlmostInjMod g := Iff.rfl

/-- Every $p$-point ultrafilter on $\mathbb{N}$ refines `Filter.cofinite`. -/
lemma IsPPoint.le_cofinite {U : Ultrafilter ℕ} (hU : U.IsPPoint) :
    (U : Filter ℕ) ≤ Filter.cofinite := hU.1

/-- Every $p$-point ultrafilter on $\mathbb{N}$ is free (`Ultrafilter.IsFree`). -/
theorem IsPPoint.isFree {U : Ultrafilter ℕ} (hU : U.IsPPoint) : U.IsFree :=
  (isFree_iff U).mpr hU.le_cofinite

/-- Characterization of `Ultrafilter.IsPPoint` using `Ultrafilter.IsFree`. -/
theorem isPPoint_iff_isFree_and_forall {U : Ultrafilter ℕ} : U.IsPPoint ↔ U.IsFree ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsBoundedMod g ∨ (U : Filter ℕ).IsAlmostInjMod g := by
  rw [isPPoint_iff, isFree_iff]

/-- Principal negative witness: no principal ultrafilter `pure n` is a $p$-point. -/
theorem not_isPPoint_pure (n : ℕ) : ¬ (pure n : Ultrafilter ℕ).IsPPoint :=
  fun h ↦ not_isFree_pure n h.isFree

/-- Puritz two-sky characterization of $p$-points on $\mathbb{N}$. -/
theorem isPPoint_iff_two_skies {U : Ultrafilter ℕ} :
    U.IsPPoint ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧ ∀ g : ℕ → ℕ,
      (U : Filter ℕ).PuritzSkyEquiv g (fun _ ↦ 0) ∨ (U : Filter ℕ).PuritzSkyEquiv g id := by
  rw [isPPoint_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ or_congr
    (Filter.puritzSkyEquiv_const_iff_isBoundedMod 0).symm
    Filter.puritzSkyEquiv_id_iff_isAlmostInjMod.symm

/-- Countable pseudointersection characterization of $p$-points on $\mathbb{N}$. -/
theorem isPPoint_iff_pseudointersection {U : Ultrafilter ℕ} :
    U.IsPPoint ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ A : ℕ → Set ℕ, (∀ n : ℕ, A n ∈ U) → ∃ X ∈ U, ∀ n : ℕ, (X \ A n).Finite := by
  classical
  refine ⟨fun ⟨hcof, hp⟩ ↦ ⟨hcof, fun A hAU ↦ ?_⟩, fun ⟨hcof, hps⟩ ↦ ⟨hcof, fun g ↦ ?_⟩⟩
  · let B : ℕ → Set ℕ := fun n ↦ ⋂ k ≤ n, A k
    have hBU : ∀ n : ℕ, B n ∈ U := fun n ↦
      (Filter.biInter_mem (Set.finite_le_nat n)).mpr fun k _ ↦ hAU k
    by_cases hinter : (⋂ n : ℕ, B n) ∈ U
    · exact ⟨⋂ n : ℕ, B n, hinter, fun n ↦ Set.finite_empty.subset fun x ⟨hx, hnot⟩ ↦
        hnot ((Set.mem_iInter₂.mp (Set.mem_iInter.mp hx n)) n le_rfl)⟩
    · have hcompl : (⋂ n : ℕ, B n)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hinter
      let g : ℕ → ℕ := fun x ↦ if hx : ∃ n : ℕ, x ∉ B n then Nat.find hx else 0
      have hgunb : ¬ (U : Filter ℕ).IsBoundedMod g := fun hb ↦ by
        rcases Filter.isBoundedMod_iff.mp hb with ⟨c, hc⟩
        obtain ⟨x, hgx, hxc, hxBc⟩ :=
          Filter.nonempty_of_mem (Filter.inter_mem hc (Filter.inter_mem hcompl (hBU c)))
        have hex : ∃ n : ℕ, x ∉ B n := by
          rw [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hxc; exact hxc
        have hg_eq : g x = Nat.find hex := dite_eq_left hex
        have hfind_le : Nat.find hex ≤ c := hg_eq ▸ hgx
        exact Nat.find_spec hex
          (Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hxBc k (hk.trans hfind_le))
      rcases Filter.isAlmostInjMod_iff.mp ((hp g).resolve_left hgunb) with ⟨X₀, hX₀U, hfin⟩
      refine ⟨X₀ ∩ (⋂ n : ℕ, B n)ᶜ, Filter.inter_mem hX₀U hcompl, fun n ↦ ?_⟩
      refine ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦ hfin k).subset ?_
      rintro x ⟨⟨hxX₀, hxc⟩, hxnotA⟩
      have hex : ∃ m : ℕ, x ∉ B m := by
        rw [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hxc; exact hxc
      have hg_eq : g x = Nat.find hex := dite_eq_left hex
      have hle : g x ≤ n := hg_eq.symm ▸ Nat.find_min' hex
        (fun hxBn ↦ hxnotA (Set.mem_iInter₂.mp hxBn n le_rfl))
      exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
        ⟨hxX₀, rfl⟩
  · by_cases hb : (U : Filter ℕ).IsBoundedMod g
    · exact Or.inl hb
    · have hnon := (not_isBoundedMod_iff_isNonconstantMod U g).mp hb
      obtain ⟨X, hXU, hfin⟩ :=
        hps (fun n ↦ {x : ℕ | g x ≠ n}) fun n ↦ Filter.isNonconstantMod_iff.mp hnon n
      exact Or.inr (Filter.isAlmostInjMod_iff.mpr
        ⟨X, hXU, fun y ↦ (hfin y).subset fun _ ⟨hxX, hgx⟩ ↦ ⟨hxX, fun hne ↦ hne hgx⟩⟩)

/-- Characterization of `Ultrafilter.IsPPoint` via `Filter.HasCountablePseudointersections`. -/
theorem isPPoint_iff_le_cofinite_and_hasCountablePseudointersections {U : Ultrafilter ℕ} :
    U.IsPPoint ↔
      (U : Filter ℕ) ≤ Filter.cofinite ∧ (U : Filter ℕ).HasCountablePseudointersections := by
  simp only [isPPoint_iff_pseudointersection, Filter.hasCountablePseudointersections_iff, mem_coe]

/-- Characterization of `Ultrafilter.IsPPoint` via `IsFree` and countable pseudointersections. -/
theorem isPPoint_iff_isFree_and_hasCountablePseudointersections {U : Ultrafilter ℕ} :
    U.IsPPoint ↔ U.IsFree ∧ (U : Filter ℕ).HasCountablePseudointersections := by
  rw [isPPoint_iff_le_cofinite_and_hasCountablePseudointersections, isFree_iff]

/-- Every $p$-point ultrafilter on $\mathbb{N}$ has countable pseudointersections. -/
theorem IsPPoint.hasCountablePseudointersections {U : Ultrafilter ℕ} (hU : U.IsPPoint) :
    (U : Filter ℕ).HasCountablePseudointersections :=
  (isPPoint_iff_le_cofinite_and_hasCountablePseudointersections.mp hU).2

/-- Strict Tukey separation $(U, \supseteq^*) <_T (U, \supseteq)$ for $p$-points on $\mathbb{N}$. -/
theorem IsPPoint.tukeyLt_modFinite_revInclusion {U : Ultrafilter ℕ} (hU : U.IsPPoint) :
    TukeyLt (U : Filter ℕ).ModFiniteInclusionPoset (U : Filter ℕ).RevInclusionPoset :=
  tukeyLt_modFinite_revInclusion_of_hasCountablePseudointersections
    hU.le_cofinite hU.hasCountablePseudointersections

/-- Relative-Tukey $(U, \supseteq^*) <_T (U, \supseteq)$ on universal sets for $p$-points. -/
theorem IsPPoint.relTukeyLt_modFinite_revInclusion {U : Ultrafilter ℕ} (hU : U.IsPPoint) :
    RelTukeyLt (Set.univ : Set (U : Filter ℕ).ModFiniteInclusionPoset)
      (Set.univ : Set (U : Filter ℕ).RevInclusionPoset) :=
  relTukeyLt_modFinite_revInclusion_of_hasCountablePseudointersections
    hU.le_cofinite hU.hasCountablePseudointersections

/-- Milovich's mod-finite Tukey-top characterization on $\mathbb{N}$ via `Ultrafilter.IsPPoint`. -/
theorem forall_isModFiniteTukeyTop_iff_forall_isTukeyTop_and_not_isPPoint :
    (∀ U : Ultrafilter ℕ, U.IsFree → U.IsModFiniteTukeyTop) ↔
      ((∀ U : Ultrafilter ℕ, U.IsFree → U.IsTukeyTop) ∧ ∀ U : Ultrafilter ℕ, ¬ U.IsPPoint) := by
  simp only [isFree_iff, isPPoint_iff_le_cofinite_and_hasCountablePseudointersections, not_and]
  exact forall_isModFiniteTukeyTop_iff_forall_isTukeyTop_and_not_pPoint

/-- Downward Rudin–Keisler preservation of $p$-points among free ultrafilters on $\mathbb{N}$. -/
theorem IsPPoint.of_rudinKeislerLe {U V : Ultrafilter ℕ}
    (hUV : U.RudinKeislerLe V) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hV : V.IsPPoint) :
    U.IsPPoint := by
  rw [isPPoint_iff_pseudointersection] at hV ⊢
  rcases rudinKeislerLe_iff.mp hUV with ⟨π, rfl⟩
  refine ⟨hU, fun A hA ↦ ?_⟩
  obtain ⟨Y, hYV, hfin⟩ := hV.2 (fun n ↦ π ⁻¹' A n) fun n ↦ Ultrafilter.mem_map.mp (hA n)
  refine ⟨π '' Y, image_mem_map π hYV, fun n ↦ ((hfin n).image π).subset ?_⟩
  rintro _ ⟨⟨y, hyY, rfl⟩, hnotA⟩; exact ⟨y, ⟨hyY, hnotA⟩, rfl⟩

/-- Rudin–Keisler equivalence invariance of $p$-points on $\mathbb{N}$. -/
theorem RudinKeislerEquiv.isPPoint_iff {U V : Ultrafilter ℕ} (h : U.RudinKeislerEquiv V) :
    U.IsPPoint ↔ V.IsPPoint := ⟨fun hU ↦ hU.of_rudinKeislerLe h.rudinKeislerLe_symm
      (h.rudinKeislerLe.le_cofinite hU.le_cofinite), fun hV ↦ hV.of_rudinKeislerLe h.rudinKeislerLe
      (h.rudinKeislerLe_symm.le_cofinite hV.le_cofinite)⟩

/-- An ultrafilter $U$ on $\mathbb{N}$ is a *$q$-point* if $U$ refines `Filter.cofinite` and every
almost injective map $g : \mathbb{N} \to \mathbb{N}$ modulo $U$ is injective modulo $U$. -/
def IsQPoint (U : Ultrafilter ℕ) : Prop := (U : Filter ℕ) ≤ Filter.cofinite ∧
    ∀ g : ℕ → ℕ, (U : Filter ℕ).IsAlmostInjMod g → (U : Filter ℕ).IsInjMod g

/-- Definitional unfolding of `Ultrafilter.IsQPoint`. -/
lemma isQPoint_def (U : Ultrafilter ℕ) : U.IsQPoint = ((U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsAlmostInjMod g → (U : Filter ℕ).IsInjMod g) := rfl

/-- Logical equivalence unfolding `Ultrafilter.IsQPoint`. -/
@[simp, grind =]
lemma isQPoint_iff {U : Ultrafilter ℕ} : U.IsQPoint ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsAlmostInjMod g → (U : Filter ℕ).IsInjMod g := Iff.rfl

/-- Every $q$-point ultrafilter on $\mathbb{N}$ refines `Filter.cofinite`. -/
lemma IsQPoint.le_cofinite {U : Ultrafilter ℕ} (hU : U.IsQPoint) :
    (U : Filter ℕ) ≤ Filter.cofinite := hU.1

/-- Every $q$-point ultrafilter on $\mathbb{N}$ is free (`Ultrafilter.IsFree`). -/
theorem IsQPoint.isFree {U : Ultrafilter ℕ} (hU : U.IsQPoint) : U.IsFree :=
  (isFree_iff U).mpr hU.le_cofinite

/-- Characterization of `Ultrafilter.IsQPoint` using `Ultrafilter.IsFree`. -/
theorem isQPoint_iff_isFree_and_forall {U : Ultrafilter ℕ} : U.IsQPoint ↔ U.IsFree ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsAlmostInjMod g → (U : Filter ℕ).IsInjMod g := by
  rw [isQPoint_iff, isFree_iff]

/-- Principal negative witness: no principal ultrafilter `pure n` is a $q$-point. -/
theorem not_isQPoint_pure (n : ℕ) : ¬ (pure n : Ultrafilter ℕ).IsQPoint :=
  fun h ↦ not_isFree_pure n h.isFree

/-- Finite-partition selector characterization of $q$-points on $\mathbb{N}$. -/
theorem isQPoint_iff_forall_finite_partition_selector {U : Ultrafilter ℕ} :
    U.IsQPoint ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ I : ℕ → Set ℕ, Filter.IsFiniteNatPartition I → ∃ X ∈ U, ∀ n : ℕ, (X ∩ I n).ncard ≤ 1 := by
  classical
  refine ⟨fun ⟨hcof, hq⟩ ↦ ⟨hcof, fun I hI ↦ ?_⟩, fun ⟨hcof, hsel⟩ ↦ ⟨hcof, fun g halm ↦ ?_⟩⟩
  · rcases Filter.isFiniteNatPartition_iff.mp hI with ⟨hfin, hdisj, hcov⟩
    have hex : ∀ x : ℕ, ∃ n : ℕ, x ∈ I n := fun x ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    let g : ℕ → ℕ := fun x ↦ Nat.find (hex x)
    have hg_mem : ∀ x : ℕ, x ∈ I (g x) := fun x ↦ Nat.find_spec (hex x)
    have hg_eq : ∀ {x n : ℕ}, x ∈ I n → g x = n := fun {x n} hxn ↦
      Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (hdisj hne) (hg_mem x) hxn
    have halm : (U : Filter ℕ).IsAlmostInjMod g := Filter.isAlmostInjMod_iff.mpr
      ⟨Set.univ, Filter.univ_mem, fun n ↦ (hfin n).subset fun x ⟨_, hgx⟩ ↦
        (hgx : g x = n) ▸ hg_mem x⟩
    obtain ⟨X, hXU, hinj⟩ := Filter.isInjMod_iff.mp (hq g halm)
    exact ⟨X, hXU, fun n ↦ (Set.ncard_le_one_iff ((hfin n).subset Set.inter_subset_right)).mpr
      fun {a b} ⟨haX, haI⟩ ⟨hbX, hbI⟩ ↦ hinj haX hbX ((hg_eq haI).trans (hg_eq hbI).symm)⟩
  · rcases Filter.isAlmostInjMod_iff.mp halm with ⟨X₀, hX₀U, hfin⟩
    let fIdx : ℕ ⊕ ℕ → Set ℕ :=
      Sum.elim (fun y ↦ X₀ ∩ g ⁻¹' {y}) (fun x ↦ if x ∈ X₀ then ∅ else {x})
    let idx : ℕ → ℕ ⊕ ℕ := fun x ↦ if x ∈ X₀ then Sum.inl (g x) else Sum.inr x
    have hfIdx_iff : ∀ (s : ℕ ⊕ ℕ) (x : ℕ), x ∈ fIdx s ↔ s = idx x := fun s x ↦ by
      rcases s with y | z <;> by_cases hx : x ∈ X₀
      · simp [fIdx, idx, hx, eq_comm]
      · simp [fIdx, idx, hx]
      · by_cases hz : z ∈ X₀ <;> simp only [fIdx, idx, Sum.elim_inr, hx, hz, ↓reduceIte]
        · simp
        · exact ⟨fun hEq ↦ False.elim (hz ((Set.mem_singleton_iff.mp hEq) ▸ hx)),
            fun h ↦ by cases h⟩
      · by_cases hz : z ∈ X₀ <;> simp only [fIdx, idx, Sum.elim_inr, hx, hz, ↓reduceIte]
        · exact ⟨False.elim, fun h ↦ False.elim (hx ((Sum.inr.inj h) ▸ hz))⟩
        · simp [eq_comm]
    let eSum : ℕ ≃ ℕ ⊕ ℕ := Equiv.natSumNatEquivNat.symm
    let P : ℕ → Set ℕ := fun k ↦ fIdx (eSum k)
    have hP : Filter.IsFiniteNatPartition P := Filter.isFiniteNatPartition_iff.mpr
      ⟨fun k ↦ by
        dsimp only [P]; rcases eSum k with y | x
        · exact hfin y
        · by_cases hx : x ∈ X₀ <;> simp [fIdx, hx],
      fun k₁ k₂ hk ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hk (eSum.injective (((hfIdx_iff _ x).mp hx₁).trans ((hfIdx_iff _ x).mp hx₂).symm)),
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr
        ⟨eSum.symm (idx x), by simp [P, hfIdx_iff]⟩⟩
    obtain ⟨X, hXU, hcard⟩ := hsel P hP
    refine Filter.isInjMod_iff.mpr ⟨X ∩ X₀, Filter.inter_mem hXU hX₀U, fun a ha b hb hEq ↦ ?_⟩
    let k := eSum.symm (Sum.inl (g a))
    have hPk : P k = X₀ ∩ g ⁻¹' {g a} := by simp [P, k, fIdx]
    exact (Set.ncard_le_one_iff ((hfin (g a)).subset Set.inter_subset_right)).mp (hPk ▸ hcard k)
      ⟨ha.1, ha.2, rfl⟩ ⟨hb.1, hb.2, hEq.symm⟩

/-- Rudin–Keisler equivalence invariance of $q$-points on $\mathbb{N}$. -/
theorem RudinKeislerEquiv.isQPoint_iff {U V : Ultrafilter ℕ} (h : U.RudinKeislerEquiv V) :
    U.IsQPoint ↔ V.IsQPoint := by
  have helper : ∀ {A B : Ultrafilter ℕ}, A.RudinKeislerEquiv B → B.IsQPoint → A.IsQPoint := by
    intro A B hAB hB
    obtain ⟨e, rfl⟩ := rudinKeislerEquiv_nat_iff_exists_equiv.mp hAB
    refine ⟨hAB.rudinKeislerLe_symm.le_cofinite hB.le_cofinite, fun g halm ↦ ?_⟩
    have halm_map : (Filter.map (⇑e) (B : Filter ℕ)).IsAlmostInjMod g := by
      rwa [← Ultrafilter.coe_map]
    obtain ⟨Y, hYB, hinj⟩ := Filter.isInjMod_iff.mp
      (hB.2 (g ∘ e) (halm_map.comp (Filter.isAlmostInjMod_of_injective _ e.injective)))
    refine Filter.isInjMod_iff.mpr ⟨e '' Y, image_mem_map e hYB, ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hEq; exact congrArg e (hinj hy₁ hy₂ hEq)
  exact ⟨helper h.symm, helper h⟩

/-- Finite-to-one pushforwards of a $q$-point are Rudin–Keisler equivalent to it. -/
theorem IsQPoint.rudinKeislerEquiv_map_of_isAlmostInjMod {V : Ultrafilter ℕ} (hV : V.IsQPoint)
    {π : ℕ → ℕ} (hπ : (V : Filter ℕ).IsAlmostInjMod π) :
    (Ultrafilter.map π V).RudinKeislerEquiv V :=
  (rudinKeislerEquiv_map_iff_isInjMod π V).mpr (hV.2 π hπ)

/-- An ultrafilter $U$ on $\mathbb{N}$ is *selective* (or *Ramsey*) if $U$ refines
`Filter.cofinite` and every $g : \mathbb{N} \to \mathbb{N}$ is bounded or injective modulo $U$. -/
def IsSelective (U : Ultrafilter ℕ) : Prop := (U : Filter ℕ) ≤ Filter.cofinite ∧
    ∀ g : ℕ → ℕ, (U : Filter ℕ).IsBoundedMod g ∨ (U : Filter ℕ).IsInjMod g

/-- Definitional unfolding of `Ultrafilter.IsSelective`. -/
lemma isSelective_def (U : Ultrafilter ℕ) : U.IsSelective = ((U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsBoundedMod g ∨ (U : Filter ℕ).IsInjMod g) := rfl

/-- Logical equivalence unfolding `Ultrafilter.IsSelective`. -/
@[simp, grind =]
lemma isSelective_iff {U : Ultrafilter ℕ} : U.IsSelective ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsBoundedMod g ∨ (U : Filter ℕ).IsInjMod g := Iff.rfl

/-- Every selective ultrafilter on $\mathbb{N}$ refines `Filter.cofinite`. -/
lemma IsSelective.le_cofinite {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    (U : Filter ℕ) ≤ Filter.cofinite := hU.1

/-- An ultrafilter on $\mathbb{N}$ is selective iff it is both a $p$-point and a $q$-point. -/
theorem isSelective_iff_isPPoint_and_isQPoint {U : Ultrafilter ℕ} :
    U.IsSelective ↔ U.IsPPoint ∧ U.IsQPoint := by
  refine ⟨fun ⟨hcof, hsel⟩ ↦ ⟨⟨hcof, fun g ↦ (hsel g).imp_right Filter.IsInjMod.isAlmostInjMod⟩,
    ⟨hcof, fun g halm ↦ (hsel g).resolve_left fun hb ↦ ?_⟩⟩,
    fun ⟨⟨hcof, hp⟩, ⟨_, hq⟩⟩ ↦ ⟨hcof, fun g ↦ (hp g).imp_right (hq g)⟩⟩
  have hnotnon := fun hnon ↦ (not_isBoundedMod_iff_isNonconstantMod U g).mpr hnon hb
  rcases (not_isNonconstantMod_iff_exists_eventuallyEq_const U g).mp hnotnon with ⟨c, hgc⟩
  rcases Filter.isAlmostInjMod_iff.mp (halm.congr hgc) with ⟨X, hXU, hfin⟩
  exact infinite_of_mem_of_le_cofinite hcof hXU (by simpa using hfin c)

/-- Every selective ultrafilter on $\mathbb{N}$ is a $p$-point. -/
lemma IsSelective.isPPoint {U : Ultrafilter ℕ} (hU : U.IsSelective) : U.IsPPoint :=
  (isSelective_iff_isPPoint_and_isQPoint.mp hU).1

/-- Every selective ultrafilter on $\mathbb{N}$ is a $q$-point. -/
lemma IsSelective.isQPoint {U : Ultrafilter ℕ} (hU : U.IsSelective) : U.IsQPoint :=
  (isSelective_iff_isPPoint_and_isQPoint.mp hU).2

/-- Every selective ultrafilter on $\mathbb{N}$ is free (`Ultrafilter.IsFree`). -/
theorem IsSelective.isFree {U : Ultrafilter ℕ} (hU : U.IsSelective) : U.IsFree :=
  hU.isPPoint.isFree

/-- Characterization of `Ultrafilter.IsSelective` using `Ultrafilter.IsFree`. -/
theorem isSelective_iff_isFree_and_forall {U : Ultrafilter ℕ} : U.IsSelective ↔ U.IsFree ∧
      ∀ g : ℕ → ℕ, (U : Filter ℕ).IsBoundedMod g ∨ (U : Filter ℕ).IsInjMod g := by
  rw [isSelective_iff, isFree_iff]

/-- Rudin–Keisler equivalence invariance of selective ultrafilters on $\mathbb{N}$. -/
theorem RudinKeislerEquiv.isSelective_iff {U V : Ultrafilter ℕ} (h : U.RudinKeislerEquiv V) :
    U.IsSelective ↔ V.IsSelective := by
  rw [isSelective_iff_isPPoint_and_isQPoint, isSelective_iff_isPPoint_and_isQPoint,
    h.isPPoint_iff, h.isQPoint_iff]

/-- Principal negative witness: no principal ultrafilter `pure n` is selective. -/
theorem not_isSelective_pure (n : ℕ) : ¬ (pure n : Ultrafilter ℕ).IsSelective :=
  fun h ↦ not_isFree_pure n h.isFree

/-- Rudin–Keisler minimality of selective ultrafilters among free ultrafilters on $\mathbb{N}$. -/
theorem IsSelective.rudinKeislerMinimal {U V : Ultrafilter ℕ}
    (hV : V.IsSelective) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hUV : U.RudinKeislerLe V) :
    U.RudinKeislerEquiv V := by
  rcases rudinKeislerLe_iff.mp hUV with ⟨π, rfl⟩
  refine (rudinKeislerEquiv_map_iff_isInjMod π V).mpr ((hV.2 π).resolve_left fun hb ↦ ?_)
  rcases Filter.isBoundedMod_iff.mp hb with ⟨c, hc⟩
  exact infinite_of_mem_of_le_cofinite hU (hc : {y : ℕ | y ≤ c} ∈ Ultrafilter.map π V)
    (Set.finite_le_nat c)

/-- An ultrafilter $U$ on $\mathbb{N}$ is *rapid* if $U$ refines `Filter.cofinite` and every
$f : \mathbb{N} \to \mathbb{N}$ is dominated by `Nat.nth (· ∈ X)` for some $X \in U$. -/
def IsRapid (U : Ultrafilter ℕ) : Prop :=
  (U : Filter ℕ) ≤ Filter.cofinite ∧ ∀ f : ℕ → ℕ, ∃ X ∈ U, ∀ k : ℕ, f k ≤ Nat.nth (· ∈ X) k

/-- Definitional unfolding of `Ultrafilter.IsRapid`. -/
lemma isRapid_def (U : Ultrafilter ℕ) : U.IsRapid = ((U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ f : ℕ → ℕ, ∃ X ∈ U, ∀ k : ℕ, f k ≤ Nat.nth (· ∈ X) k) := rfl

/-- Logical equivalence unfolding `Ultrafilter.IsRapid`. -/
@[simp, grind =]
lemma isRapid_iff {U : Ultrafilter ℕ} : U.IsRapid ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ f : ℕ → ℕ, ∃ X ∈ U, ∀ k : ℕ, f k ≤ Nat.nth (· ∈ X) k := Iff.rfl

/-- Every rapid ultrafilter on $\mathbb{N}$ refines `Filter.cofinite`. -/
lemma IsRapid.le_cofinite {U : Ultrafilter ℕ} (hU : U.IsRapid) :
    (U : Filter ℕ) ≤ Filter.cofinite := hU.1

/-- Every rapid ultrafilter on $\mathbb{N}$ is free (`Ultrafilter.IsFree`). -/
theorem IsRapid.isFree {U : Ultrafilter ℕ} (hU : U.IsRapid) : U.IsFree :=
  (isFree_iff U).mpr hU.le_cofinite

/-- Characterization of `Ultrafilter.IsRapid` using `Ultrafilter.IsFree`. -/
theorem isRapid_iff_isFree_and_forall {U : Ultrafilter ℕ} :
    U.IsRapid ↔ U.IsFree ∧ ∀ f : ℕ → ℕ, ∃ X ∈ U, ∀ k : ℕ, f k ≤ Nat.nth (· ∈ X) k := by
  rw [isRapid_iff, isFree_iff]

/-- Principal negative witness: no principal ultrafilter `pure n` is rapid. -/
theorem not_isRapid_pure (n : ℕ) : ¬ (pure n : Ultrafilter ℕ).IsRapid :=
  fun h ↦ not_isFree_pure n h.isFree

private lemma ncard_inter_Iio_eq_count (X : Set ℕ) [DecidablePred (· ∈ X)] (n : ℕ) :
    (X ∩ Set.Iio n).ncard = Nat.count (· ∈ X) n := by
  have hEq : X ∩ Set.Iio n = ↑({x ∈ Finset.range n | x ∈ X}) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]; exact and_comm
  rw [hEq, Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]

private lemma ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι) (t : ι → Set α)
    (ht : ∀ i ∈ s, (t i).Finite) : (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  let f : ι → Finset α := fun i ↦ if hi : i ∈ s then (ht i hi).toFinset else ∅
  have hEq : (⋃ i ∈ s, t i) = ↑(s.biUnion f) := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨fun ⟨i, his, hxt⟩ ↦ ⟨i, his, by simp [f, dite_eq_left his, hxt]⟩,
      fun ⟨i, his, hxf⟩ ↦ ⟨i, his, by simpa [f, dite_eq_left his] using hxf⟩⟩
  rw [hEq, Set.ncard_coe_finset]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi ↦ by
    simp only [f, dite_eq_left hi, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, le_rfl])

private def prefixSup (g : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup g

private lemma le_prefixSup (g : ℕ → ℕ) (n : ℕ) : g n ≤ prefixSup g n :=
  Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma monotone_prefixSup (g : ℕ → ℕ) : Monotone (prefixSup g) :=
  fun _ _ hmn ↦ Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))

/-- Initial-segment cardinality characterization of rapid ultrafilters on $\mathbb{N}$. -/
theorem isRapid_iff_forall_exists_ncard_inter_Iio_le {U : Ultrafilter ℕ} :
    U.IsRapid ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ g : ℕ → ℕ, ∃ X ∈ U, ∀ k : ℕ, (X ∩ Set.Iio (g k)).ncard ≤ k := by
  classical
  rw [isRapid_iff]
  refine and_congr_right fun hcof ↦ ⟨fun hrap g ↦ ?_, fun hcnt f ↦ ?_⟩
  · obtain ⟨X, hXU, hdom⟩ := hrap g
    have hXinf : {n : ℕ | n ∈ X}.Infinite := infinite_of_mem_of_le_cofinite hcof hXU
    refine ⟨X, hXU, fun k ↦ ?_⟩
    rw [ncard_inter_Iio_eq_count]
    exact not_lt.mp fun hlt ↦ not_lt_of_ge (hdom k) ((Nat.lt_nth_iff_count_lt hXinf).mp hlt)
  · obtain ⟨X, hXU, hle⟩ := hcnt f
    have hXinf : {n : ℕ | n ∈ X}.Infinite := infinite_of_mem_of_le_cofinite hcof hXU
    refine ⟨X, hXU, fun k ↦ not_lt.mp fun hlt ↦ ?_⟩
    have hcnt_lt := (Nat.lt_nth_iff_count_lt hXinf).mpr hlt
    have hle_k := ncard_inter_Iio_eq_count X (f k) ▸ hle k
    omega

private lemma isFiniteNatPartition_Ico_of_strictMono {b : ℕ → ℕ}
    (hb : StrictMono b) (hb0 : 0 < b 0) :
    Filter.IsFiniteNatPartition (fun m : ℕ ↦ Set.Ico (if m = 0 then 0 else b (m - 1)) (b m)) := by
  let lo : ℕ → ℕ := fun m ↦ if m = 0 then 0 else b (m - 1)
  have hgt_id : ∀ m : ℕ, m < b m := fun m ↦ by
    induction m with
    | zero => exact hb0
    | succ k ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (hb (Nat.lt_succ_self k))
  have hmono : ∀ m₁ m₂ : ℕ, m₁ < m₂ → Disjoint (Set.Ico (lo m₁) (b m₁)) (Set.Ico (lo m₂) (b m₂)) :=
    fun m₁ m₂ hlt ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
      have := hb.monotone (by omega : m₁ ≤ d); have : b d ≤ x := hx₂.1; have : x < b m₁ := hx₁.2
      omega
  refine Filter.isFiniteNatPartition_iff.mpr ⟨fun _ ↦ Set.finite_Ico _ _,
    fun m₁ m₂ hne ↦ (lt_or_gt_of_ne hne).elim (hmono m₁ m₂) fun h ↦ (hmono m₂ m₁ h).symm,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_⟩
  have hex : ∃ m : ℕ, x < b m := ⟨x, hgt_id x⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases hm0 : Nat.find hex = 0
  · simp [hm0]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    simpa [lo, hd] using Nat.le_of_not_lt (Nat.find_min hex (by omega))

/-- Every $q$-point on $\mathbb{N}$ is rapid. -/
theorem IsQPoint.isRapid {U : Ultrafilter ℕ} (hU : U.IsQPoint) : U.IsRapid := by
  rw [isRapid_iff_forall_exists_ncard_inter_Iio_le]
  refine ⟨hU.le_cofinite, fun g ↦ ?_⟩
  let b : ℕ → ℕ := fun m ↦
    Nat.rec (max (g 0) (g 1) + 1) (fun k acc ↦ max (acc + 1) (g (k + 2) + 1)) m
  have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun _ ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let I : ℕ → Set ℕ := fun m ↦ Set.Ico (if m = 0 then 0 else b (m - 1)) (b m)
  have hpart := isFiniteNatPartition_Ico_of_strictMono hb_strict (Nat.succ_pos _)
  obtain ⟨S, hSU, hsel⟩ := (isQPoint_iff_forall_finite_partition_selector.mp hU).2 I hpart
  rcases Filter.isFiniteNatPartition_iff.mp hpart with ⟨hIfin, -, hIcov⟩
  let X : Set ℕ := S ∩ (Set.Iio (g 0))ᶜ
  refine ⟨X, Filter.inter_mem hSU (compl_mem_of_finite hU.le_cofinite (Set.finite_lt_nat (g 0))),
    fun k ↦ ?_⟩
  cases k with
  | zero =>
    have hEq : X ∩ Set.Iio (g 0) = ∅ := by ext x; simp [X]
    simp [hEq]
  | succ d =>
    have hgd_le : g (d + 1) ≤ b d := by
      cases d with
      | zero => exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _))
      | succ _ => exact le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    have hsub : X ∩ Set.Iio (g (d + 1)) ⊆ ⋃ m ∈ Finset.range (d + 1), (S ∩ I m) := by
      rintro x ⟨⟨hxS, _⟩, hxg⟩
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hIcov ▸ Set.mem_univ x)
      have hm_le : m ≤ d := by
        by_contra! hdm
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have := hb_strict.monotone (by omega : d ≤ r)
        have : b r ≤ x := hxm.1; have : x < b d := lt_of_lt_of_le hxg hgd_le; omega
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)) ⟨hxS, hxm⟩
    have hfin_p : ∀ m, (S ∩ I m).Finite := fun m ↦ (hIfin m).subset Set.inter_subset_right
    have hfin_u := (Finset.range (d + 1)).finite_toSet.biUnion fun m _ ↦ hfin_p m
    exact (Set.ncard_le_ncard hsub hfin_u).trans
      ((ncard_biUnion_finset_le _ _ fun m _ ↦ hfin_p m).trans
        ((Finset.sum_le_sum fun m _ ↦ hsel m).trans_eq (by simp)))

/-- Every selective ultrafilter on $\mathbb{N}$ is rapid. -/
lemma IsSelective.isRapid {U : Ultrafilter ℕ} (hU : U.IsSelective) : U.IsRapid :=
  hU.isQPoint.isRapid

private lemma sum_Icc_two_pow (M : ℕ) : ∑ m ∈ Finset.Icc 1 M, 2 ^ m = 2 ^ (M + 1) - 2 := by
  induction M with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have := Nat.one_le_pow d 2 (by omega)
    rw [show 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) by rw [Nat.pow_succ]; omega]
    rw [show 2 ^ (d + 1) = 2 * 2 ^ d by rw [Nat.pow_succ]; omega] at *; omega

/-- Finite-partition semi-selector characterization of rapid ultrafilters on $\mathbb{N}$. -/
theorem isRapid_iff_forall_finite_partition_ncard_le {U : Ultrafilter ℕ} :
    U.IsRapid ↔ (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ I : ℕ → Set ℕ, Filter.IsFiniteNatPartition I → ∃ X ∈ U, ∀ n : ℕ, (X ∩ I n).ncard ≤ n := by
  classical
  rw [isRapid_iff_forall_exists_ncard_inter_Iio_le]
  refine and_congr_right fun hcof ↦ ⟨fun hrap I hpart ↦ ?_, fun hsemi g ↦ ?_⟩
  · rcases Filter.isFiniteNatPartition_iff.mp hpart with ⟨hIfin, -, -⟩
    let g : ℕ → ℕ := fun n ↦ ((hIfin n).toFinset.sup id) + 1
    obtain ⟨X₀, hX₀U, hle⟩ := hrap g
    refine ⟨X₀ ∩ (I 0)ᶜ, Filter.inter_mem hX₀U (compl_mem_of_finite hcof (hIfin 0)), fun n ↦ ?_⟩
    cases n with
    | zero =>
      have hEq : (X₀ ∩ (I 0)ᶜ) ∩ I 0 = ∅ := by ext x; simp
      simp [hEq]
    | succ d =>
      have hsub : (X₀ ∩ (I 0)ᶜ) ∩ I (d + 1) ⊆ X₀ ∩ Set.Iio (g (d + 1)) := fun x ⟨⟨hxX₀, _⟩, hxI⟩ ↦
        ⟨hxX₀, Nat.lt_succ_of_le
          (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hIfin (d + 1))).mpr hxI))⟩
      exact (Set.ncard_le_ncard hsub ((Set.finite_lt_nat _).subset Set.inter_subset_right)).trans
        (hle (d + 1))
  · let G := prefixSup g
    let b : ℕ → ℕ := fun m ↦
      Nat.rec (G 3 + 1) (fun k acc ↦ max (acc + 1) (G (2 ^ (k + 3) - 1) + 1)) m
    have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun _ ↦
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hG_lt_b : ∀ m : ℕ, G (2 ^ (m + 2) - 1) < b m := fun m ↦ by
      cases m with
      | zero => exact Nat.lt_succ_self (G 3)
      | succ _ => exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    let J : ℕ → Set ℕ := fun m ↦ Set.Ico (if m = 0 then 0 else b (m - 1)) (b m)
    have hJ := Filter.isFiniteNatPartition_iff.mp
      (isFiniteNatPartition_Ico_of_strictMono hb_strict (Nat.succ_pos _))
    let I : ℕ → Set ℕ := fun n ↦ if hp : ∃ m : ℕ, n = 2 ^ m then J (Nat.find hp) else ∅
    have hI_pow : ∀ m : ℕ, I (2 ^ m) = J m := fun m ↦ by
      have hp : ∃ m' : ℕ, 2 ^ m = 2 ^ m' := ⟨m, rfl⟩
      have hfm : Nat.find hp = m :=
        (Nat.pow_right_injective (by omega : 2 ≤ 2) (Nat.find_spec hp)).symm
      simp only [I, dite_eq_left hp, hfm]
    have hpartI : Filter.IsFiniteNatPartition I := Filter.isFiniteNatPartition_iff.mpr
      ⟨fun n ↦ by dsimp only [I]; split_ifs; exacts [hJ.1 _, Set.finite_empty],
      fun n₁ n₂ hne ↦ by
        dsimp only [I]; split_ifs with hp₁ hp₂
        · exact hJ.2.1 fun hEq ↦ hne ((Nat.find_spec hp₁).trans (hEq ▸ (Nat.find_spec hp₂).symm))
        all_goals simp,
      Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hJ.2.2 ▸ Set.mem_univ x)
        exact Set.mem_iUnion.mpr ⟨2 ^ m, (hI_pow m).symm ▸ hxm⟩⟩
    obtain ⟨S, hSU, hsel⟩ := hsemi I hpartI
    let X : Set ℕ := S ∩ (J 0)ᶜ
    refine ⟨X, Filter.inter_mem hSU (compl_mem_of_finite hcof (hJ.1 0)), fun k ↦ ?_⟩
    have hge_b0 : ∀ x ∈ X, b 0 ≤ x := fun x ⟨_, hxJ0⟩ ↦
      Nat.le_of_not_lt fun hlt ↦ hxJ0 ⟨Nat.zero_le x, hlt⟩
    by_cases hk1 : k ≤ 1
    · have hgk : g k ≤ b 0 :=
        (le_prefixSup g k).trans ((monotone_prefixSup g (by omega : k ≤ 3)).trans
          (le_of_lt (hG_lt_b 0)))
      have hEq : X ∩ Set.Iio (g k) = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hxX, hxg⟩ ↦ by
        have hlt : x < g k := hxg; have := hge_b0 x hxX; omega
      simp [hEq]
    · let L := Nat.log 2 k
      have hL_ge_1 : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
      have hpow_le : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : k ≤ 2 ^ (L + 1) - 1 :=
        Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) k)
      have hg_le_b : g k ≤ b (L - 1) := by
        have hlt := hG_lt_b (L - 1)
        rw [show (L - 1) + 2 = L + 1 by omega] at hlt
        exact (le_prefixSup g k).trans ((monotone_prefixSup g hlt_pow).trans (le_of_lt hlt))
      have hsub : X ∩ Set.Iio (g k) ⊆ ⋃ m ∈ Finset.Icc 1 (L - 1), (S ∩ J m) := by
        rintro x ⟨hxX, hxg⟩
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hJ.2.2 ▸ Set.mem_univ x)
        have hxb0 : b 0 ≤ x := hge_b0 x hxX
        have hxbL : x < b (L - 1) := lt_of_lt_of_le hxg hg_le_b
        have hm_pos : 1 ≤ m := by
          by_contra! hm0
          have hm_eq : m = 0 := by omega
          have : x < b 0 := hm_eq ▸ hxm.2
          omega
        have hm_le : m ≤ L - 1 := by
          by_contra! hlt_m
          obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          have := hb_strict.monotone (by omega : L - 1 ≤ d)
          have : b d ≤ x := hxm.1
          omega
        exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩) ⟨hxX.1, hxm⟩
      have hfin_p : ∀ m, (S ∩ J m).Finite := fun m ↦ (hJ.1 m).subset Set.inter_subset_right
      have hfin_u := (Finset.Icc 1 (L - 1)).finite_toSet.biUnion fun m _ ↦ hfin_p m
      have hcard_le : (X ∩ Set.Iio (g k)).ncard ≤ 2 ^ L - 2 :=
        (Set.ncard_le_ncard hsub hfin_u).trans
          ((ncard_biUnion_finset_le _ _ fun m _ ↦ hfin_p m).trans
            ((Finset.sum_le_sum fun m _ ↦ hI_pow m ▸ hsel (2 ^ m)).trans_eq
              (by rw [sum_Icc_two_pow (L - 1), show (L - 1) + 1 = L by omega])))
      omega

/-- Finite-to-one pushforwards of rapid ultrafilters on $\mathbb{N}$ are rapid. -/
theorem IsRapid.map_of_isAlmostInjMod {V : Ultrafilter ℕ} (hV : V.IsRapid)
    {π : ℕ → ℕ} (hπ : (V : Filter ℕ).IsAlmostInjMod π) : (Ultrafilter.map π V).IsRapid := by
  classical
  rcases Filter.isAlmostInjMod_iff.mp hπ with ⟨Y₀, hY₀V, hfin⟩
  rw [isRapid_iff_forall_exists_ncard_inter_Iio_le]
  refine ⟨fun S hS ↦ ?_, fun g ↦ ?_⟩
  · have hpre_fin : (Y₀ ∩ π ⁻¹' Sᶜ).Finite := by
      have hEq : Y₀ ∩ π ⁻¹' Sᶜ = ⋃ z ∈ Sᶜ, (Y₀ ∩ π ⁻¹' {z}) := by ext; simp
      exact hEq ▸ (Filter.mem_cofinite.mp hS).biUnion fun z _ ↦ hfin z
    exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset
      (Filter.inter_mem hY₀V (compl_mem_of_finite hV.le_cofinite hpre_fin))
      fun y ⟨hy₀, hnot⟩ ↦ Classical.byContradiction fun hnotS ↦ hnot ⟨hy₀, hnotS⟩)
  · let h : ℕ → ℕ := fun k ↦
      ((Finset.range (g k)).biUnion fun z ↦ (hfin z).toFinset).sup id + 1
    obtain ⟨Y₁, hY₁V, hle⟩ := (isRapid_iff_forall_exists_ncard_inter_Iio_le.mp hV).2 h
    refine ⟨π '' (Y₀ ∩ Y₁), image_mem_map π (Filter.inter_mem hY₀V hY₁V), fun k ↦ ?_⟩
    have hsub : π '' (Y₀ ∩ Y₁) ∩ Set.Iio (g k) ⊆ π '' (Y₁ ∩ Set.Iio (h k)) := by
      rintro _ ⟨⟨y, ⟨hy₀, hy₁⟩, rfl⟩, hπy⟩
      refine ⟨y, ⟨hy₁, Nat.lt_succ_of_le (Finset.le_sup (f := id) ?_)⟩, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨π y, Finset.mem_range.mpr hπy,
        (Set.Finite.mem_toFinset (hfin (π y))).mpr ⟨hy₀, rfl⟩⟩
    have hfin_seg : (Y₁ ∩ Set.Iio (h k)).Finite :=
      (Set.finite_lt_nat (h k)).subset Set.inter_subset_right
    exact (Set.ncard_le_ncard hsub (hfin_seg.image π)).trans
      ((Set.ncard_image_le hfin_seg).trans (hle k))

/-- Rudin–Keisler equivalence invariance of rapid ultrafilters on $\mathbb{N}$. -/
theorem RudinKeislerEquiv.isRapid_iff {U V : Ultrafilter ℕ} (h : U.RudinKeislerEquiv V) :
    U.IsRapid ↔ V.IsRapid := by
  have helper : ∀ {A B : Ultrafilter ℕ}, A.RudinKeislerEquiv B → B.IsRapid → A.IsRapid := by
    intro A B hAB hB
    obtain ⟨π, hπ, rfl⟩ := rudinKeislerEquiv_iff_exists_isInjMod.mp hAB
    exact hB.map_of_isAlmostInjMod hπ.isAlmostInjMod
  exact ⟨helper h.symm, helper h⟩

/-- No ultrafilter $W \equiv_{\mathrm{RK}} U \cdot V$ for nonprincipal $U, V$ is a $q$-point. -/
theorem not_isQPoint_of_equiv_fubiniProd {U V W : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hV : (V : Filter ℕ) ≤ Filter.cofinite)
    (hW : W.RudinKeislerEquiv (U.fubiniProd V)) : ¬ W.IsQPoint := by
  intro hWq
  obtain ⟨f, hf_inj, hf_map⟩ := rudinKeislerEquiv_iff_exists_isInjMod.mp hW.symm
  have halm_snd : ((U.fubiniProd V : Ultrafilter (ℕ × ℕ)) : Filter (ℕ × ℕ)).IsAlmostInjMod
      Prod.snd := Filter.isAlmostInjMod_iff.mpr
    ⟨{p : ℕ × ℕ | p.1 ≤ p.2}, le_mem_fubiniProd_of_le_cofinite U hV, fun n ↦
      ((Set.finite_le_nat n).image fun m ↦ (m, n)).subset fun ⟨m, k⟩ ⟨hmk, hkn⟩ ↦ by
        cases (hkn : k = n); exact ⟨m, hmk, rfl⟩⟩
  have halm_map : (Filter.map f (W : Filter ℕ)).IsAlmostInjMod Prod.snd := by
    rwa [← Ultrafilter.coe_map, hf_map]
  have hinj_comp := hWq.2 (Prod.snd ∘ f) (halm_map.comp hf_inj.isAlmostInjMod)
  have hmap_V : Ultrafilter.map (Prod.snd ∘ f) W = V := by
    rw [← Ultrafilter.map_map, hf_map, map_snd_fubiniProd]
  have heq_VW : V.RudinKeislerEquiv W :=
    hmap_V ▸ (rudinKeislerEquiv_map_iff_isInjMod (Prod.snd ∘ f) W).mpr hinj_comp
  exact (rudinKeislerLt_fubiniProd_right hU V).not_rudinKeislerEquiv (heq_VW.trans hW)

/-- No ultrafilter $W \equiv_{\mathrm{RK}} U \cdot V$ for nonprincipal $U, V$ is a $p$-point. -/
theorem not_isPPoint_of_equiv_fubiniProd {U V W : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hV : (V : Filter ℕ) ≤ Filter.cofinite)
    (hW : W.RudinKeislerEquiv (U.fubiniProd V)) : ¬ W.IsPPoint := by
  intro hWp
  obtain ⟨f, _, hf_map⟩ := rudinKeislerEquiv_iff_exists_isInjMod.mp hW.symm
  let g : ℕ → ℕ := Prod.fst ∘ f
  have hmap_U : Ultrafilter.map g W = U := by
    rw [← Ultrafilter.map_map, hf_map, map_fst_fubiniProd]
  rcases hWp.2 g with hbd | halm
  · rcases Filter.isBoundedMod_iff.mp hbd with ⟨c, hc⟩
    have hcU : {i : ℕ | i ≤ c} ∈ U := by rw [← hmap_U, Ultrafilter.mem_map]; exact hc
    exact infinite_of_mem_of_le_cofinite hU hcU (Set.finite_le_nat c)
  · rcases Filter.isAlmostInjMod_iff.mp halm with ⟨X, hXW, hfin⟩
    have hfX : f '' X ∈ U.fubiniProd V := hf_map ▸ image_mem_map f hXW
    obtain ⟨i₀, hi₀V⟩ := Filter.nonempty_of_mem (mem_fubiniProd_iff.mp hfX)
    have hsub : (Prod.mk i₀) '' {j : ℕ | (i₀, j) ∈ f '' X} ⊆ f '' (X ∩ g ⁻¹' {i₀}) := by
      rintro _ ⟨j, ⟨x, hxX, hfx⟩, rfl⟩; exact ⟨x, ⟨hxX, congrArg Prod.fst hfx⟩, hfx⟩
    exact infinite_of_mem_of_le_cofinite hV hi₀V
      ((((hfin i₀).image f).subset hsub).of_finite_image (Prod.mk_right_injective i₀).injOn)

/-- No ultrafilter $W \equiv_{\mathrm{RK}} U \cdot V$ for nonprincipal $U, V$ is selective. -/
theorem not_isSelective_of_equiv_fubiniProd {U V W : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hV : (V : Filter ℕ) ≤ Filter.cofinite)
    (hW : W.RudinKeislerEquiv (U.fubiniProd V)) : ¬ W.IsSelective :=
  fun h ↦ not_isPPoint_of_equiv_fubiniProd hU hV hW h.isPPoint

/-- Unconditional $\mathrm{ZFC}$ witness: a free non-$p$-point ultrafilter on $\mathbb{N}$. -/
theorem exists_isFree_and_not_isPPoint : ∃ U : Ultrafilter ℕ, U.IsFree ∧ ¬ U.IsPPoint :=
  let H := Filter.hyperfilter ℕ; ⟨Ultrafilter.map Nat.pairEquiv (H.fubiniProd H),
    (isFree_iff _).mpr ((RudinKeislerEquiv.of_equiv Nat.pairEquiv _).symm.rudinKeislerLe.le_cofinite
      (fubiniProd_le_cofinite_left Filter.hyperfilter_le_cofinite)),
    not_isPPoint_of_equiv_fubiniProd Filter.hyperfilter_le_cofinite
      Filter.hyperfilter_le_cofinite (RudinKeislerEquiv.of_equiv Nat.pairEquiv _)⟩

/-- Unconditional $\mathrm{ZFC}$ witness: a free non-$q$-point ultrafilter on $\mathbb{N}$. -/
theorem exists_isFree_and_not_isQPoint : ∃ U : Ultrafilter ℕ, U.IsFree ∧ ¬ U.IsQPoint :=
  let H := Filter.hyperfilter ℕ; ⟨Ultrafilter.map Nat.pairEquiv (H.fubiniProd H),
    (isFree_iff _).mpr ((RudinKeislerEquiv.of_equiv Nat.pairEquiv _).symm.rudinKeislerLe.le_cofinite
      (fubiniProd_le_cofinite_left Filter.hyperfilter_le_cofinite)),
    not_isQPoint_of_equiv_fubiniProd Filter.hyperfilter_le_cofinite
      Filter.hyperfilter_le_cofinite (RudinKeislerEquiv.of_equiv Nat.pairEquiv _)⟩

/-- Unconditional $\mathrm{ZFC}$ witness: a free non-selective ultrafilter on $\mathbb{N}$. -/
theorem exists_isFree_and_not_isSelective : ∃ U : Ultrafilter ℕ, U.IsFree ∧ ¬ U.IsSelective :=
  let ⟨U, hfree, hnotP⟩ := exists_isFree_and_not_isPPoint
  ⟨U, hfree, fun hsel ↦ hnotP hsel.isPPoint⟩

private lemma sum_range_sub_le_two_pow (L : ℕ) (hL : 1 ≤ L) :
    ∑ i ∈ Finset.range L, (L - i) ≤ 2 ^ L := by
  have haux : ∀ d : ℕ, d + 2 ≤ 2 ^ (d + 1) ∧
      ∑ i ∈ Finset.range (d + 1), (d + 1 - i) ≤ 2 ^ (d + 1) := fun d ↦ by
    induction d with
    | zero => simp
    | succ k ih =>
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have := Nat.one_le_pow k 2 (by omega)
      have hge2 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨by omega, ?_⟩
      rw [Finset.sum_range_succ',
        show ∑ j ∈ Finset.range (k + 1), (k + 2 - (j + 1)) =
          ∑ j ∈ Finset.range (k + 1), (k + 1 - j) from Finset.sum_congr rfl fun _ _ ↦ by omega]
      omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  exact (haux d).2

/-- For rapid $V$, `Ultrafilter.map Nat.pairEquiv (U.fubiniProd V)` is rapid on $\mathbb{N}$. -/
theorem isRapid_map_pairEquiv_fubiniProd (U : Ultrafilter ℕ) {V : Ultrafilter ℕ}
    (hV : V.IsRapid) : (Ultrafilter.map Nat.pairEquiv (U.fubiniProd V)).IsRapid := by
  rw [isRapid_iff_forall_exists_ncard_inter_Iio_le]
  refine ⟨(RudinKeislerEquiv.of_equiv Nat.pairEquiv _).symm.rudinKeislerLe.le_cofinite
    (fubiniProd_le_cofinite_right hV.le_cofinite), fun g ↦ ?_⟩
  let h : ℕ → ℕ → ℕ := fun i r ↦ prefixSup g (2 ^ (i + r + 1))
  choose B hBV hB_le using fun i : ℕ ↦
    (isRapid_iff_forall_exists_ncard_inter_Iio_le.mp hV).2 (h i)
  let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.2 ∈ B p.1}
  let Z : Set ℕ := Nat.pairEquiv '' S
  refine ⟨Z, image_mem_map Nat.pairEquiv (mem_fubiniProd_iff.mpr (Filter.Eventually.of_forall hBV)),
    fun k ↦ ?_⟩
  have hempty_B0 : ∀ i : ℕ, B i ∩ Set.Iio (h i 0) = ∅ := fun i ↦
    (Set.ncard_eq_zero ((Set.finite_lt_nat (h i 0)).subset Set.inter_subset_right)).mp
      (Nat.le_zero.mp (hB_le i 0))
  by_cases hk1 : k ≤ 1
  · have hEq : Z ∩ Set.Iio (g k) = ∅ := Set.eq_empty_of_forall_notMem fun z ↦ by
      rintro ⟨⟨⟨i, j⟩, hjB, rfl⟩, hlt⟩
      have := Nat.one_le_pow i 2 (by omega)
      have hk_pow : k ≤ 2 ^ (i + 0 + 1) := by rw [Nat.add_zero, Nat.pow_succ]; omega
      have hj_lt : j < h i 0 := lt_of_le_of_lt (Nat.right_le_pair i j)
        (lt_of_lt_of_le hlt ((le_prefixSup g k).trans (monotone_prefixSup g hk_pow)))
      exact Set.notMem_empty j (hempty_B0 i ▸ ⟨hjB, hj_lt⟩)
    simp [hEq]
  · let L := Nat.log 2 k
    have hL_ge_1 : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
    have hpow_le : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hk_le_pow : k ≤ 2 ^ (L + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) k)
    let piece : ℕ → Set ℕ := fun i ↦ (Nat.pair i) '' (B i ∩ Set.Iio (h i (L - i)))
    have hpiece_fin : ∀ i : ℕ, (piece i).Finite := fun i ↦
      ((Set.finite_lt_nat _).subset Set.inter_subset_right).image (Nat.pair i)
    have hsub : Z ∩ Set.Iio (g k) ⊆ ⋃ i ∈ Finset.range L, piece i := by
      rintro _ ⟨⟨⟨i, j⟩, hjB, rfl⟩, hlt⟩
      have hi_lt : i < L := by
        by_contra! hLi
        have hk_pow : k ≤ 2 ^ (i + 0 + 1) :=
          hk_le_pow.trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hj_lt : j < h i 0 := lt_of_le_of_lt (Nat.right_le_pair i j)
          (lt_of_lt_of_le hlt ((le_prefixSup g k).trans (monotone_prefixSup g hk_pow)))
        exact Set.notMem_empty j (hempty_B0 i ▸ ⟨hjB, hj_lt⟩)
      have hk_pow : k ≤ 2 ^ (i + (L - i) + 1) := by rwa [show i + (L - i) + 1 = L + 1 by omega]
      have hj_lt : j < h i (L - i) := lt_of_le_of_lt (Nat.right_le_pair i j)
        (lt_of_lt_of_le hlt ((le_prefixSup g k).trans (monotone_prefixSup g hk_pow)))
      exact Set.mem_biUnion (Finset.mem_range.mpr hi_lt) ⟨j, ⟨hjB, hj_lt⟩, rfl⟩
    have hfin_u := (Finset.range L).finite_toSet.biUnion fun i _ ↦ hpiece_fin i
    exact (Set.ncard_le_ncard hsub hfin_u).trans
      ((ncard_biUnion_finset_le _ _ fun i _ ↦ hpiece_fin i).trans
        ((Finset.sum_le_sum fun i _ ↦
            (Set.ncard_image_le ((Set.finite_lt_nat _).subset Set.inter_subset_right)).trans
              (hB_le i (L - i))).trans
          ((sum_range_sub_le_two_pow L hL_ge_1).trans hpow_le)))

/-- **Miller's Theorem**: if $V$ is rapid and $W \equiv_{\mathrm{RK}} U \cdot V$, $W$ is rapid. -/
theorem IsRapid.of_equiv_fubiniProd_right {U V W : Ultrafilter ℕ}
    (hW : W.RudinKeislerEquiv (U.fubiniProd V)) (hV : V.IsRapid) : W.IsRapid :=
  (hW.trans (RudinKeislerEquiv.of_equiv Nat.pairEquiv (U.fubiniProd V)).symm).isRapid_iff.mpr
    (isRapid_map_pairEquiv_fubiniProd U hV)

private def IsLogSparse (E : Set ℕ) : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, (E ∩ Set.Iio (2 ^ m)).ncard ≤ C * (m + 1)

private lemma not_isLogSparse_univ : ¬ IsLogSparse Set.univ := by
  rintro ⟨C, hC⟩
  have hlin : ∀ d : ℕ, 2 * d + 15 < 2 ^ (d + 6) := fun d ↦ by
    induction d with | zero => omega | succ k ih => rw [Nat.pow_succ]; omega
  have hsq : ∀ d : ℕ, (d + 7) * (d + 7) < 2 ^ (d + 6) := fun d ↦ by
    induction d with
    | zero => omega
    | succ k ih =>
      have hl := hlin k
      rw [show (k + 8) * (k + 8) = (k + 7) * (k + 7) + (2 * k + 15) by ring, Nat.pow_succ]; omega
  have hm := hC (C + 6)
  rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range] at hm
  exact not_lt_of_ge (hm.trans (Nat.mul_le_mul (by omega) (by omega))) (hsq C)

/-- In $\mathrm{ZFC}$, there exists a non-rapid cofinite-refining ultrafilter on $\mathbb{N}$. -/
theorem exists_le_cofinite_and_not_isRapid :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite ∧ ¬ U.IsRapid := by
  let F : Filter ℕ :=
    { sets := {A : Set ℕ | IsLogSparse Aᶜ}
      univ_sets := ⟨0, fun _ ↦ by simp⟩
      sets_of_superset := fun {A B} ⟨C, hC⟩ hAB ↦ ⟨C, fun m ↦
        (Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.compl_subset_compl.mpr hAB))
          ((Set.finite_lt_nat _).subset Set.inter_subset_right)).trans (hC m)⟩
      inter_sets := fun {A B} ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ ⟨C₁ + C₂, fun m ↦ by
        have hEq : (A ∩ B)ᶜ ∩ Set.Iio (2 ^ m) =
            (Aᶜ ∩ Set.Iio (2 ^ m)) ∪ (Bᶜ ∩ Set.Iio (2 ^ m)) := by
          ext; simp [Set.union_inter_distrib_right]
        exact hEq ▸ (Set.ncard_union_le _ _).trans
          ((Nat.add_le_add (hC₁ m) (hC₂ m)).trans_eq (Nat.add_mul C₁ C₂ (m + 1)).symm)⟩ }
  have : F.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hempty : (∅ : Set ℕ) ∈ F := hbot ▸ Filter.mem_bot
    have huniv : IsLogSparse (∅ : Set ℕ)ᶜ := hempty
    exact not_isLogSparse_univ (by simpa only [Set.compl_empty] using huniv)
  have hF_cof : F ≤ Filter.cofinite := fun S hS ↦ ⟨Sᶜ.ncard, fun m ↦
    (Set.ncard_le_ncard Set.inter_subset_left (Filter.mem_cofinite.mp hS)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))⟩
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  refine ⟨U, hUF.trans hF_cof, fun hrap ↦ ?_⟩
  obtain ⟨X, hXU, hle⟩ :=
    (isRapid_iff_forall_exists_ncard_inter_Iio_le.mp hrap).2 (fun m ↦ 2 ^ m)
  have hXcF : Xᶜ ∈ F := ⟨1, fun m ↦ by
    simpa only [compl_compl, one_mul] using (hle m).trans (Nat.le_succ m)⟩
  exact U.empty_notMem (Set.inter_compl_self X ▸ Filter.inter_mem hXU (hUF hXcF))

/-- In $\mathrm{ZFC}$, there exists a free non-rapid ultrafilter on $\mathbb{N}$. -/
theorem exists_isFree_and_not_isRapid : ∃ U : Ultrafilter ℕ, U.IsFree ∧ ¬ U.IsRapid := by
  simpa only [isFree_iff] using exists_le_cofinite_and_not_isRapid

/-- Any rapid $V$ yields nonprincipal $U \le_{\mathrm{RK}} W$ with $W$ rapid and $U$ not rapid. -/
theorem IsRapid.exists_rudinKeislerLe_not_isRapid {V : Ultrafilter ℕ} (hV : V.IsRapid) :
    ∃ U W : Ultrafilter ℕ,
      (U : Filter ℕ) ≤ Filter.cofinite ∧ W.IsRapid ∧ U.RudinKeislerLe W ∧ ¬ U.IsRapid := by
  obtain ⟨U, hU_cof, hU_nrap⟩ := exists_le_cofinite_and_not_isRapid
  exact ⟨U, Ultrafilter.map Nat.pairEquiv (U.fubiniProd V), hU_cof,
    isRapid_map_pairEquiv_fubiniProd U hV, (rudinKeislerLe_fubiniProd_left U V).trans
      (RudinKeislerEquiv.of_equiv Nat.pairEquiv (U.fubiniProd V)).rudinKeislerLe_symm, hU_nrap⟩

private lemma exists_infinite_subset_const_or_injOn {X : Set ℕ} (hX : X.Infinite) (g : ℕ → ℕ) :
    ∃ Y ⊆ X, Y.Infinite ∧ ((∃ c : ℕ, ∀ y ∈ Y, g y = c) ∨ Set.InjOn g Y) := by
  classical
  by_cases hc : ∃ c : ℕ, (X ∩ g ⁻¹' {c}).Infinite
  · rcases hc with ⟨c, hinf⟩
    exact ⟨X ∩ g ⁻¹' {c}, Set.inter_subset_left, hinf, Or.inl ⟨c, fun _ hy ↦ hy.2⟩⟩
  · have hfin_fib : ∀ c : ℕ, (X ∩ g ⁻¹' {c}).Finite := fun c ↦
      Set.not_infinite.mp fun hinf ↦ hc ⟨c, hinf⟩
    have hinf_img : (g '' X).Infinite := fun hfin ↦ hX ((hfin.biUnion fun c _ ↦ hfin_fib c).subset
      fun x hx ↦ Set.mem_biUnion ⟨x, hx, rfl⟩ ⟨hx, rfl⟩)
    choose pick hpickX hpick_eq using fun k : ℕ ↦
      (Set.mem_image g X _).mp (Nat.nth_mem_of_infinite hinf_img k)
    have hpick_inj : Function.Injective pick := fun i j hij ↦
      Nat.nth_injective hinf_img ((hpick_eq i).symm.trans ((congrArg g hij).trans (hpick_eq j)))
    refine ⟨Set.range pick, ?_, Set.infinite_range_of_injective hpick_inj, Or.inr ?_⟩
    · rintro _ ⟨k, rfl⟩; exact hpickX k
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hEq
      exact congrArg pick (Nat.nth_injective hinf_img
        ((hpick_eq i).symm.trans (hEq.trans (hpick_eq j))))

private lemma exists_infinite_pseudointersection_of_countable {ι : Type*} [Countable ι]
    (A : ι → Set ℕ) (hfin_inter : ∀ F : Finset ι, (⋂ i ∈ F, A i).Infinite) :
    ∃ X : Set ℕ, X.Infinite ∧ ∀ i : ι, (X \ A i).Finite := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨seq, hsurj⟩ := exists_surjective_nat ι
    let B : ℕ → Set ℕ := fun m ↦ ⋂ k ∈ Finset.Iic m, A (seq k)
    have hB_inf : ∀ m : ℕ, (B m).Infinite := fun m ↦ by
      have hEq : B m = ⋂ i ∈ (Finset.Iic m).image seq, A i := by ext; simp [B]
      exact hEq ▸ hfin_inter ((Finset.Iic m).image seq)
    let pick : ℕ → ℕ := fun m ↦ Nat.rec (hB_inf 0).nonempty.choose
      (fun k prev ↦ ((hB_inf (k + 1)).sdiff (Set.finite_le_nat prev)).nonempty.choose) m
    have hpick_mem : ∀ m : ℕ, pick m ∈ B m := fun m ↦ by
      cases m with
      | zero => exact (hB_inf 0).nonempty.choose_spec
      | succ k =>
        exact (((hB_inf (k + 1)).sdiff (Set.finite_le_nat (pick k))).nonempty.choose_spec).1
    have hpick_strict : StrictMono pick := strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_not_ge
      (((hB_inf (k + 1)).sdiff (Set.finite_le_nat (pick k))).nonempty.choose_spec).2
    refine ⟨Set.range pick, Set.infinite_range_of_injective hpick_strict.injective, fun i ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hsurj i
    refine ((Finset.range n).finite_toSet.image pick).subset ?_
    rintro _ ⟨⟨m, rfl⟩, hnotA⟩
    have hlt : m < n := Classical.byContradiction fun hnm ↦
      hnotA ((Set.mem_iInter₂.mp (hpick_mem m)) n (Finset.mem_Iic.mpr (not_lt.mp hnm)))
    exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩
  · exact ⟨Set.univ, Set.infinite_univ, fun i ↦ (hne ⟨i⟩).elim⟩

/-- Under $2^{\aleph_0} = \aleph_1$ (`𝔠 = ℵ₁`), a selective ultrafilter exists on $\mathbb{N}$. -/
theorem exists_isSelective_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, U.IsSelective := by
  classical
  let T : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hcard : #(ℕ → ℕ) = (𝔠 : Cardinal.{0}) := by simp
  have hout : #T = (ℵ₁ : Cardinal.{0}) := by simp [T]
  obtain ⟨e⟩ := Cardinal.eq.mp ((hcard.trans hCH).trans hout.symm)
  have hcnt : ∀ b : T, (Set.Iio b).Countable := fun b ↦ by
    have hcnt_ord : (Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0})).Countable :=
      Cardinal.countable_Iio_of_lt_omega_one (by simpa using (Ordinal.ToType.mk.symm b).property)
    have : Countable (Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0})) := hcnt_ord.to_subtype
    let emb : Set.Iio b → Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0}) :=
      fun x ↦ ⟨(Ordinal.ToType.mk.symm x.val : Ordinal.{0}),
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.property⟩
    have hinj : Function.Injective emb := fun x₁ x₂ hEq ↦ by
      have hval : (emb x₁).val = (emb x₂).val := congrArg Subtype.val hEq
      exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext hval))
    exact Set.countable_coe_iff.mp hinj.countable
  let GoodChainBelow (b : T) (fam : ∀ a : Set.Iio b, Set ℕ) : Prop :=
    (∀ a : Set.Iio b, (fam a).Infinite) ∧
      ∀ a₁ a₂ : Set.Iio b, a₁ ≤ a₂ → ((fam a₂) \ (fam a₁)).Finite
  have hfin_inter : ∀ {b : T} {fam : ∀ a : Set.Iio b, Set ℕ},
      GoodChainBelow b fam → ∀ s : Finset (Set.Iio b), (⋂ a ∈ s, fam a).Infinite := by
    intro b fam ⟨hinf, hdiff⟩ s
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simpa using Set.infinite_univ
    · let m : Set.Iio b := s.max' hsne
      have hdiff_fin : (fam m \ ⋂ a ∈ s, fam a).Finite := by
        have hEq : fam m \ ⋂ a ∈ s, fam a = ⋃ a ∈ s, (fam m \ fam a) := by ext; simp
        exact hEq ▸ s.finite_toSet.biUnion fun a ha ↦ hdiff a m (s.le_max' a ha)
      exact fun hfin ↦ hinf m ((hdiff_fin.union hfin).subset fun x hx ↦
        (em (x ∈ ⋂ a ∈ s, fam a)).symm.imp (fun hnot ↦ ⟨hx, hnot⟩) id)
  let step : ∀ (b : T), (∀ a < b, Set ℕ) → Set ℕ := fun b rec ↦
    let fam : ∀ a : Set.Iio b, Set ℕ := fun a ↦ rec a.val a.property
    if hgood : GoodChainBelow b fam then
      let hpseudo := @exists_infinite_pseudointersection_of_countable (Set.Iio b)
        (hcnt b).to_subtype fam (hfin_inter hgood)
      (exists_infinite_subset_const_or_injOn hpseudo.choose_spec.1 (e.symm b)).choose
    else Set.univ
  let wfT : WellFounded (· < · : T → T → Prop) := IsWellOrder.wf
  let X : T → Set ℕ := WellFounded.fix wfT step
  have hchain : ∀ b : T, (X b).Infinite ∧ (∀ a < b, (X b \ X a).Finite) ∧
      ((∃ c : ℕ, ∀ y ∈ X b, e.symm b y = c) ∨ Set.InjOn (e.symm b) (X b)) := fun b ↦
    wfT.induction (C := fun b ↦ (X b).Infinite ∧ (∀ a < b, (X b \ X a).Finite) ∧
      ((∃ c : ℕ, ∀ y ∈ X b, e.symm b y = c) ∨ Set.InjOn (e.symm b) (X b))) b fun b ih ↦ by
      let fam : ∀ a : Set.Iio b, Set ℕ := fun a ↦ X a.val
      have hgood : GoodChainBelow b fam := ⟨fun a ↦ (ih a.val a.property).1, fun a₁ a₂ hle ↦ by
        rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hle) with hlt | hEq
        · exact (ih a₂.val a₂.property).2.1 a₁.val hlt
        · simp [fam, hEq]⟩
      have hstep_b : X b = step b (fun a _ ↦ X a) := WellFounded.fix_eq wfT step b
      dsimp only [step] at hstep_b; rw [dite_eq_left hgood] at hstep_b
      let hpseudo := @exists_infinite_pseudointersection_of_countable (Set.Iio b)
        (hcnt b).to_subtype fam (hfin_inter hgood)
      let hsel := exists_infinite_subset_const_or_injOn hpseudo.choose_spec.1 (e.symm b)
      have hXb : X b = hsel.choose := hstep_b; rw [hXb]
      exact ⟨hsel.choose_spec.2.1, fun a hab ↦
        (hpseudo.choose_spec.2 ⟨a, hab⟩).subset (Set.sdiff_subset_sdiff_left hsel.choose_spec.1),
        hsel.choose_spec.2.2⟩
  have hle_diff : ∀ {a b : T}, a ≤ b → (X b \ X a).Finite := fun hab ↦
    (lt_or_eq_of_le hab).elim (fun hlt ↦ (hchain _).2.1 _ hlt) fun hEq ↦ by simp [hEq]
  let F : Filter ℕ := Filter.cofinite ⊓ ⨅ b : T, Filter.principal (X b)
  have : F.NeBot := by
    have : Nonempty T := ⟨e (fun _ ↦ 0)⟩
    have hd : Directed (· ≥ ·) (fun b : T ↦ Filter.cofinite ⊓ Filter.principal (X b)) :=
      fun a b ↦ by
        have hsub : ∀ {c : T}, c ≤ max a b → Filter.cofinite ⊓ Filter.principal (X (max a b)) ≤
            Filter.cofinite ⊓ Filter.principal (X c) := fun hc S hS ↦ by
          rw [Filter.mem_inf_principal] at hS ⊢
          have hcof : (X (max a b) \ X _)ᶜ ∈ Filter.cofinite :=
            Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hle_diff hc)
          filter_upwards [hS, hcof] with x hxS hnot hxmax
          exact hxS (Classical.byContradiction fun hnotX ↦ hnot ⟨hxmax, hnotX⟩)
        exact ⟨max a b, hsub (le_max_left a b), hsub (le_max_right a b)⟩
    rw [show F = ⨅ b : T, (Filter.cofinite ⊓ Filter.principal (X b)) from inf_iInf]
    refine Filter.iInf_neBot_of_directed hd fun b ↦ Filter.inf_principal_neBot_iff.mpr fun S hS ↦ ?_
    by_contra hnot
    exact (hchain b).1 ((Filter.mem_cofinite.mp hS).subset fun x hx hxS ↦ hnot ⟨x, hxS, hx⟩)
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  refine ⟨U, hUF.trans inf_le_left, fun g ↦ ?_⟩
  let b : T := e g
  have hXbU : X b ∈ U := hUF (inf_le_right.trans
    (iInf_le (fun a : T ↦ Filter.principal (X a)) b) (Filter.mem_principal_self (X b)))
  have heg : e.symm b = g := e.symm_apply_apply g
  rcases (hchain b).2.2 with ⟨c, hc⟩ | hinj
  · exact Or.inl (Filter.isBoundedMod_iff.mpr ⟨c, Filter.mem_of_superset hXbU fun y hy ↦
      le_of_eq (heg ▸ hc y hy)⟩)
  · exact Or.inr (Filter.isInjMod_iff.mpr ⟨X b, hXbU, heg ▸ hinj⟩)

/-- Under $2^{\aleph_0} = \aleph_1$ (`𝔠 = ℵ₁`), there exists a $p$-point on $\mathbb{N}$. -/
theorem exists_isPPoint_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, U.IsPPoint :=
  let ⟨U, hU⟩ := exists_isSelective_of_continuum_eq_aleph_one hCH; ⟨U, hU.isPPoint⟩

/-- Under $2^{\aleph_0} = \aleph_1$ (`𝔠 = ℵ₁`), there exists a $q$-point on $\mathbb{N}$. -/
theorem exists_isQPoint_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, U.IsQPoint :=
  let ⟨U, hU⟩ := exists_isSelective_of_continuum_eq_aleph_one hCH; ⟨U, hU.isQPoint⟩

/-- Under $2^{\aleph_0} = \aleph_1$ (`𝔠 = ℵ₁`), there exists a rapid ultrafilter on $\mathbb{N}$. -/
theorem exists_isRapid_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, U.IsRapid :=
  let ⟨U, hU⟩ := exists_isSelective_of_continuum_eq_aleph_one hCH; ⟨U, hU.isRapid⟩

end Ultrafilter

end RapidUltrafilter
