module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Combinatorics.BlockDesign.OrthogonalArray
public import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence

import PaperLib.Combinatorics.BlockDesign.SkolemSteinerTriple
import PaperLib.Combinatorics.Design.KeevashExistence

/-!
# Asymptotic Existence, Transport, and Base Cases for `t`-Designs and `t`-GDDs

Canonical existence theory for combinatorial `t`-`(Γ, L, lam)`-designs (`Finset.IsTDesign`) and
group divisible `t`-`(m, q, L, 1)`-designs (`BlockDesign.IsTGDD` and `Finset.IsTGDD`),
combining equivalence invariance, necessity divisibility, constructive base cases,
hypothesis-sharpness counterexamples under standard Lean axioms, and the deep asymptotic existence
pillars:

1. **Equivalence Transport and Canonical Fiber Reindexing**:
   - `BlockDesign.isTGDD_map_iff` and `Finset.isTGDD_map_iff` transport GDDs along compatible point
     and group bijections.
   - `BlockDesign.exists_equiv_prod_of_card_fiber` identifies any partition `g : X → ι` of `m`
     equal-sized fibers of cardinality `q` with `(Fin m × Fin q, Fin m, Prod.fst)`.
2. **Constructive Base Cases and `1`-GDDs**:
   - Complete transverse `t`-`(m, q, t, 1)`-GDDs (`BlockDesign.exists_isTGDD_same`),
     complete `t`-`(Γ, t, 1)`-designs (`Finset.exists_isTDesign_same`), Bose `2`-`(Γ, 3, 1)` Steiner
     triple systems for `Γ % 6 = 3` (`Finset.exists_isTDesign_two_three_one_of_mod_six_eq_three`),
     and lexicographic contiguous-slice `1`-`(m, q, L, 1)`-GDDs (`BlockDesign.lexSliceBlocks`,
     `BlockDesign.exists_isTGDD_one_iff`).
3. **Sharpness Counterexamples**:
   - Nonexistence for simple `t`-`(Γ, t, lam)`-designs when `2 ≤ lam`
     (`Finset.not_exists_isTDesign_same_two_le_lam`).
   - Nonexistence of `2`-`(16, 6, 1)`-designs and `2`-`(4, 2, 4, 1)`-GDDs despite satisfying all
     divisibility conditions (`Finset.not_exists_isTDesign_two_sixteen_six_one`,
     `BlockDesign.not_exists_isTGDD_four_two_four_one`), showing that the asymptotic thresholds
     `Γ₀` and `q₀` cannot be eliminated.
4. **Asymptotic Existence Corollaries**:
   - `Finset.keevash_exists_isTDesign` (asymptotic existence of `t`-designs deduced from
     `PaperLib.BlockDesign.exists_threshold_isTDesign_fin` and `Finset.exists_isTDesign_same`).
   - `BlockDesign.mohacsy_exists_isTGDD` (Mohácsy / Chowla–Erdős–Straus / Keevash asymptotic
     existence of `t`-`(m, q, L, 1)`-GDDs, deduced from
     `PaperLib.BlockDesign.exists_threshold_isTGDD_fin` for `t < L` and
     `BlockDesign.exists_isTGDD_same` for `t = L`).
   - Arbitrary-carrier and specialized `@[megatheorem_corollary]` consequences.
   - In contrast, `Finset.exists_isTDesign_two_three_one_of_large` uses the Bose and Skolem
     constructions and needs no asymptotic existence theorem.

## Main declarations

- `BlockDesign.isTGDD_map_iff`, `Finset.isTGDD_map_iff`,
  `BlockDesign.exists_equiv_prod_of_card_fiber`: `Equiv` transport and fiber canonicalization.
- `BlockDesign.lexSliceBlock`, `BlockDesign.lexSliceBlocks`,
  `BlockDesign.isTGDD_lexSliceBlocks`, `BlockDesign.exists_isTGDD_one_iff`: constructive
  characterization of `1`-`(m, q, L, 1)`-GDDs.
- `Finset.exists_isTDesign_same`, `Finset.exists_isTDesign_two_three_one_of_mod_six_eq_three`,
  `BlockDesign.exists_isTGDD_same`: constructive existence results under standard Lean axioms.
- `Finset.not_exists_isTDesign_same_two_le_lam`, `Finset.not_exists_isTDesign_two_sixteen_six_one`,
  `BlockDesign.not_exists_isTGDD_four_two_four_one`: sharpness counterexamples under standard Lean
  axioms.
- `Finset.keevash_exists_isTDesign`, `Finset.keevash_exists_isTDesign_of_dvd`,
  `Finset.keevash_exists_isTDesign_of_card`, `BlockDesign.mohacsy_exists_isTGDD`,
  `BlockDesign.mohacsy_exists_isTGDD_of_dvd`, `BlockDesign.mohacsy_exists_isTGDD_of_fiber_card`:
  asymptotic existence pillars and corollaries.

## References

* Minquan Cheng, Kai Wan, Petros Elia, Giuseppe Caire, *Coded Caching Schemes for Multiaccess
  Topologies via Combinatorial Design*, arXiv:2310.20239 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace BlockDesign

section EquivTransport

private lemma isTGDD_map_mp {X Y ι κ β γ : Type*}
    [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ] [Fintype β] [Fintype γ]
    {t m q L lam : ℕ} {g : X → ι} {g' : Y → κ} {B : β → Finset X}
    (eX : X ≃ Y) (eι : ι ≃ κ) (eβ : γ ≃ β) (hcompat : ∀ x, g' (eX x) = eι (g x))
    (hB : IsTGDD t m q L lam g B) :
    IsTGDD t m q L lam g' (fun c ↦ (B (eβ c)).map eX.toEmbedding) := by
  classical
  have hcard_k : Fintype.card κ = m := (Fintype.card_congr eι.symm).trans hB.card_groups
  have hfib' : ∀ k : κ, (Finset.univ.filter fun y : Y ↦ g' y = k).card = q := fun k ↦ by
    rw [← hB.card_fiber (eι.symm k)]
    refine Finset.card_bij (fun y _ ↦ eX.symm y) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ eX.symm.injective h) (fun x hx ↦ ?_)
    · rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, eι.injective ?_⟩
      rw [← hcompat, eX.apply_symm_apply, eι.apply_symm_apply, hy.2]
    · rw [Finset.mem_filter] at hx
      exact ⟨eX x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hcompat, hx.2, eι.apply_symm_apply]⟩, eX.symm_apply_apply x⟩
  rw [isTGDD_iff]
  refine ⟨hcard_k, hfib', hB.pos_groupSize, hB.pos, hB.t_le_L, hB.L_le_m, fun c ↦ ?_,
    fun T' hT' hT'_inj ↦ ?_⟩
  · refine ⟨(Finset.card_map _).trans (hB.card_block (eβ c)), fun y₁ hy₁ y₂ hy₂ hg ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_map] at hy₁ hy₂
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    simp only [Equiv.coe_toEmbedding] at hg ⊢
    rw [hcompat, hcompat] at hg
    rw [hB.injOn_block (eβ c) hx₁ hx₂ (eι.injective hg)]
  · let T : Finset X := T'.map eX.symm.toEmbedding
    have hT_card : T.card = t := (Finset.card_map _).trans hT'
    have hT_inj : Set.InjOn g (T : Set X) := by
      intro x₁ hx₁ x₂ hx₂ hg
      rw [Finset.mem_coe, Finset.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases hx₂ with ⟨y₂, hy₂, rfl⟩
      simp only [Equiv.coe_toEmbedding] at hg ⊢
      have hg' : g' y₁ = g' y₂ := by
        calc
          g' y₁ = g' (eX (eX.symm y₁)) := by simp
          _ = eι (g (eX.symm y₁)) := hcompat _
          _ = eι (g (eX.symm y₂)) := congrArg eι hg
          _ = g' (eX (eX.symm y₂)) := (hcompat _).symm
          _ = g' y₂ := by simp
      rw [hT'_inj hy₁ hy₂ hg']
    rw [← hB.card_filter_subset_eq hT_card hT_inj]
    refine Finset.card_bij (fun c _ ↦ eβ c) (fun c hc ↦ ?_)
      (fun _ _ _ _ h ↦ eβ.injective h) (fun j hj ↦ ?_)
    · rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      rw [Finset.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hy_map : y ∈ (B (eβ c)).map eX.toEmbedding := hc.2 hy
      rcases Finset.mem_map.mp hy_map with ⟨x₀, hx₀, hx₀y⟩
      have hx₀_eq : x₀ = eX.symm y := eX.eq_symm_apply.mpr hx₀y
      exact hx₀_eq ▸ hx₀
    · rw [Finset.mem_filter] at hj
      refine ⟨eβ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩,
        eβ.apply_symm_apply j⟩
      rw [Finset.mem_map, eβ.apply_symm_apply]
      exact ⟨eX.symm y, hj.2 (Finset.mem_map_of_mem _ hy), eX.apply_symm_apply y⟩

/-- Transporting an indexed block family along compatible equivalences `eX : X ≃ Y`, `eι : ι ≃ κ`,
and `eβ : γ ≃ β` preserves and reflects `BlockDesign.IsTGDD`. -/
theorem isTGDD_map_iff {X Y ι κ β γ : Type*}
    [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ] [Fintype β] [Fintype γ]
    {t m q L lam : ℕ} {g : X → ι} {g' : Y → κ} {B : β → Finset X}
    (eX : X ≃ Y) (eι : ι ≃ κ) (eβ : γ ≃ β) (hcompat : ∀ x, g' (eX x) = eι (g x)) :
    IsTGDD t m q L lam g' (fun c ↦ (B (eβ c)).map eX.toEmbedding) ↔
      IsTGDD t m q L lam g B := by
  refine ⟨fun h ↦ ?_, isTGDD_map_mp eX eι eβ hcompat⟩
  have hcompat_symm : ∀ y, g (eX.symm y) = eι.symm (g' y) := fun y ↦ by
    apply eι.injective
    rw [eι.apply_symm_apply, ← hcompat, eX.apply_symm_apply]
  have hback := isTGDD_map_mp eX.symm eι.symm eβ.symm hcompat_symm h
  have hfun : (fun j : β ↦ (((B (eβ (eβ.symm j))).map eX.toEmbedding).map
      eX.symm.toEmbedding)) = B := by
    ext j x
    simp
  rwa [hfun] at hback

/-- Any finite partition map `g : X → ι` with `|ι| = m` and uniform fiber size `q` admits
compatible bijections `eX : Fin m × Fin q ≃ X` and `eι : Fin m ≃ ι` identifying `g` with
`Prod.fst`. -/
theorem exists_equiv_prod_of_card_fiber {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    {g : X → ι} {m q : ℕ} (hm : Fintype.card ι = m)
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = q) :
    ∃ (eX : Fin m × Fin q ≃ X) (eι : Fin m ≃ ι), ∀ p, g (eX p) = eι p.1 := by
  classical
  let eι : Fin m ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  let fibEquiv : ∀ i : Fin m, Fin q ≃ {x : X // g x = eι i} := fun i ↦
    (Fintype.equivFinOfCardEq (by
      simpa [Fintype.card_subtype] using hfib (eι i))).symm
  let eX : Fin m × Fin q ≃ X :=
    ((Equiv.sigmaEquivProd (Fin m) (Fin q)).symm.trans
      ((Equiv.sigmaCongrRight fibEquiv).trans
        ((Equiv.sigmaCongrLeft eι).trans (Equiv.sigmaFiberEquiv g))))
  refine ⟨eX, eι, fun ⟨i, j⟩ ↦ ?_⟩
  change g ((Equiv.sigmaFiberEquiv g) ⟨eι i, fibEquiv i j⟩) = eι i
  simp [(fibEquiv i j).property]

end EquivTransport

end BlockDesign

namespace Finset

/-- Transporting a simple block family along compatible equivalences `eX : X ≃ Y` and `eι : ι ≃ κ`
preserves and reflects `Finset.IsTGDD`. -/
theorem isTGDD_map_iff {X Y ι κ : Type*} [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ]
    {t m q L lam : ℕ} {g : X → ι} {g' : Y → κ} {B : Finset (Finset X)}
    (eX : X ≃ Y) (eι : ι ≃ κ) (hcompat : ∀ x, g' (eX x) = eι (g x)) :
    (B.map (Finset.mapEmbedding eX.toEmbedding).toEmbedding).IsTGDD t m q L lam g' ↔
      B.IsTGDD t m q L lam g := by
  classical
  let B' := B.map (Finset.mapEmbedding eX.toEmbedding).toEmbedding
  let eβ : B' ≃ B :=
    { toFun := fun b ↦ ⟨b.val.map eX.symm.toEmbedding, by
        rcases Finset.mem_map.mp b.property with ⟨a, ha, ha_eq⟩
        have hsub : b.val = a.map eX.toEmbedding := by simpa using ha_eq.symm
        rw [hsub]
        simpa [Finset.map_map] using ha⟩
      invFun := fun a ↦ ⟨a.val.map eX.toEmbedding, Finset.mem_map_of_mem _ a.property⟩
      left_inv := fun b ↦ Subtype.ext (by
        ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨x, ⟨y', hy', hy'x⟩, hxy⟩ ↦ by
          rw [← hxy, ← hy'x, eX.apply_symm_apply]; exact hy',
          fun hy ↦ ⟨eX.symm y, ⟨y, hy, rfl⟩, eX.apply_symm_apply y⟩⟩)
      right_inv := fun a ↦ Subtype.ext (by ext x; simp) }
  have hfun : (fun c : B' ↦ ((eβ c).val).map eX.toEmbedding) = fun c : B' ↦ c.val := by
    ext c y
    simp only [eβ, Equiv.coe_fn_mk, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, ⟨y', hy', hy'x⟩, hxy⟩ ↦ by
      rw [← hxy, ← hy'x, eX.apply_symm_apply]; exact hy',
      fun hy ↦ ⟨eX.symm y, ⟨y, hy, rfl⟩, eX.apply_symm_apply y⟩⟩
  rw [Finset.isTGDD_def, Finset.isTGDD_def, ← hfun]
  exact BlockDesign.isTGDD_map_iff eX eι eβ hcompat

/-- Existence of a simple `t-(m, q, L, lam)` GDD on any `(X, ι, g)` with `|ι| = m` and uniform
fiber size `q` is equivalent to existence on `(Fin m × Fin q, Fin m, Prod.fst)`. -/
theorem isTGDD_iff_exists_fin_prod {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    {g : X → ι} {t m q L lam : ℕ} (hm : Fintype.card ι = m)
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = q) :
    (∃ B : Finset (Finset X), B.IsTGDD t m q L lam g) ↔
      ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q L lam Prod.fst := by
  obtain ⟨eX, eι, hcompat⟩ := BlockDesign.exists_equiv_prod_of_card_fiber hm hfib
  constructor
  · rintro ⟨B, hB⟩
    have hcompat_symm : ∀ y, (eX.symm y).1 = eι.symm (g y) := fun y ↦ by
      apply eι.injective
      rw [eι.apply_symm_apply, ← hcompat (eX.symm y), eX.apply_symm_apply]
    exact ⟨B.map (Finset.mapEmbedding eX.symm.toEmbedding).toEmbedding,
      (isTGDD_map_iff eX.symm eι.symm hcompat_symm).mpr hB⟩
  · rintro ⟨B, hB⟩
    exact ⟨B.map (Finset.mapEmbedding eX.toEmbedding).toEmbedding,
      (isTGDD_map_iff eX eι hcompat).mpr hB⟩

end Finset

namespace BlockDesign

section ConstructiveBaseCases

/-- Linear index decoding on `Fin m × Fin q`, used to form lexicographic contiguous `L`-slices
that meet every group `{i} × Fin q` in at most one point whenever `L ≤ m`. -/
def lexSliceBlock (m q L : ℕ) [NeZero m] [NeZero q] (j : ℕ) : Finset (Fin m × Fin q) :=
  Finset.univ.image fun r : Fin L ↦
    (Fin.ofNat m (j * L + r.val), Fin.ofNat q ((j * L + r.val) / m))

/-- Definitional unfolding of `BlockDesign.lexSliceBlock`. -/
lemma lexSliceBlock_def (m q L : ℕ) [NeZero m] [NeZero q] (j : ℕ) :
    lexSliceBlock m q L j = Finset.univ.image (fun r : Fin L ↦
      (Fin.ofNat m (j * L + r.val), Fin.ofNat q ((j * L + r.val) / m))) := rfl

/-- Membership characterization for `BlockDesign.lexSliceBlock`. -/
@[simp, grind =]
lemma mem_lexSliceBlock_iff {m q L : ℕ} [NeZero m] [NeZero q] {j : ℕ} {p : Fin m × Fin q} :
    p ∈ lexSliceBlock m q L j ↔
      ∃ r : Fin L, (Fin.ofNat m (j * L + r.val), Fin.ofNat q ((j * L + r.val) / m)) = p := by
  simp [lexSliceBlock_def]

/-- The family of `m * q / L` consecutive lexicographic `L`-slices on `Fin m × Fin q`. -/
def lexSliceBlocks (m q L : ℕ) [NeZero m] [NeZero q] : Finset (Finset (Fin m × Fin q)) :=
  (Finset.range (m * q / L)).image (lexSliceBlock m q L)

/-- Definitional unfolding of `BlockDesign.lexSliceBlocks`. -/
lemma lexSliceBlocks_def (m q L : ℕ) [NeZero m] [NeZero q] :
    lexSliceBlocks m q L = (Finset.range (m * q / L)).image (lexSliceBlock m q L) := rfl

/-- Membership characterization for `BlockDesign.lexSliceBlocks`. -/
@[simp, grind =]
lemma mem_lexSliceBlocks_iff {m q L : ℕ} [NeZero m] [NeZero q] {B : Finset (Fin m × Fin q)} :
    B ∈ lexSliceBlocks m q L ↔ ∃ j < m * q / L, lexSliceBlock m q L j = B := by
  simp [lexSliceBlocks_def]

private lemma lexSlice_fst_inj {m L : ℕ} [NeZero m] (hLm : L ≤ m) (j : ℕ) :
    Function.Injective fun r : Fin L ↦ Fin.ofNat m (j * L + r.val) := by
  intro r₁ r₂ hr
  have hmod : (j * L + r₁.val) % m = (j * L + r₂.val) % m := by
    simpa [Fin.ext_iff, Fin.val_ofNat] using hr
  have hr₁ : r₁.val < m := r₁.isLt.trans_le hLm
  have hr₂ : r₂.val < m := r₂.isLt.trans_le hLm
  have hdiff : ((j * L + r₁.val : ℕ) : ℤ) % (m : ℤ) = ((j * L + r₂.val : ℕ) : ℤ) % (m : ℤ) := by
    exact_mod_cast hmod
  have hm0 : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have hsub : ((j * L + r₁.val : ℕ) : ℤ) - ((j * L + r₂.val : ℕ) : ℤ) =
      (r₁.val : ℤ) - (r₂.val : ℤ) := by push_cast; ring
  have hdvd : (m : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
    rw [← hsub, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hdiff, sub_self]
    simp
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    nlinarith [show -(m : ℤ) < (r₁.val : ℤ) - (r₂.val : ℤ) by omega,
      show (r₁.val : ℤ) - (r₂.val : ℤ) < m by omega]
  rw [hk0, mul_zero, sub_eq_zero] at hk
  exact Fin.ext (by exact_mod_cast hk)

/-- Every lexicographic slice `BlockDesign.lexSliceBlock m q L j` has size `L` and injective first
projection when `L ≤ m`. -/
lemma card_and_injOn_lexSliceBlock {m q L : ℕ} [NeZero m] [NeZero q] (hLm : L ≤ m) (j : ℕ) :
    (lexSliceBlock m q L j).card = L ∧
      Set.InjOn Prod.fst (lexSliceBlock m q L j : Set (Fin m × Fin q)) := by
  have hinj_pair : Function.Injective fun r : Fin L ↦
      (Fin.ofNat m (j * L + r.val), Fin.ofNat q ((j * L + r.val) / m)) := fun r₁ r₂ h ↦
    lexSlice_fst_inj hLm j (congrArg Prod.fst h)
  refine ⟨?_, ?_⟩
  · rw [lexSliceBlock_def, Finset.card_image_of_injective _ hinj_pair, Finset.card_fin]
  · intro p₁ hp₁ p₂ hp₂ hfst
    rcases mem_lexSliceBlock_iff.mp hp₁ with ⟨r₁, rfl⟩
    rcases mem_lexSliceBlock_iff.mp hp₂ with ⟨r₂, rfl⟩
    have hr := lexSlice_fst_inj hLm j hfst
    subst hr; rfl

/-- Constructive `1`-`(m, q, L, 1)`-GDD: whenever `1 ≤ L ≤ m`, `[NeZero m]`, `[NeZero q]`, and
`L ∣ m * q`, `BlockDesign.lexSliceBlocks m q L` is a simple `1`-`(m, q, L, 1)`-GDD on
`Fin m × Fin q`. -/
theorem isTGDD_lexSliceBlocks {m q L : ℕ} [NeZero m] [NeZero q]
    (hL : 1 ≤ L) (hLm : L ≤ m) (hdvd : L ∣ m * q) :
    (lexSliceBlocks m q L).IsTGDD 1 m q L 1 Prod.fst := by
  have hm_pos : 0 < m := NeZero.pos m
  have hq : 0 < q := NeZero.pos q
  have hfib : ∀ i : Fin m, (Finset.univ.filter fun x : Fin m × Fin q ↦ x.1 = i).card = q :=
    fun i ↦ by
      have hbij : (Finset.univ.filter fun x : Fin m × Fin q ↦ x.1 = i).card =
          (Finset.univ : Finset (Fin q)).card := by
        refine Finset.card_bij (fun x _ ↦ x.2) (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ hx ↦ ?_)
          (fun b _ ↦ ⟨(i, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        rw [Finset.mem_filter] at hx₁ hx₂
        exact Prod.ext (hx₁.2.trans hx₂.2.symm) hx
      simpa using hbij
  rw [Finset.isTGDD_iff]
  refine ⟨Fintype.card_fin m, hfib, hq, Nat.one_pos, hL, hLm, fun B hB ↦ ?_, fun T hT _ ↦ ?_⟩
  · rcases mem_lexSliceBlocks_iff.mp hB with ⟨j, _, rfl⟩
    exact card_and_injOn_lexSliceBlock hLm j
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hT
    rcases p with ⟨u, v⟩
    set k : ℕ := v.val * m + u.val
    have hk_lt : k < m * q := by
      have hv1 : v.val + 1 ≤ q := v.isLt
      calc
        v.val * m + u.val < v.val * m + m := Nat.add_lt_add_left u.isLt _
        _ = (v.val + 1) * m := by ring
        _ ≤ q * m := Nat.mul_le_mul_right m hv1
        _ = m * q := mul_comm q m
    set j₀ : ℕ := k / L
    set r₀_val : ℕ := k % L
    have hj₀_lt : j₀ < m * q / L := Nat.div_lt_div_of_lt_of_dvd hdvd hk_lt
    let r₀ : Fin L := ⟨r₀_val, Nat.mod_lt k hL⟩
    have hk_eq : j₀ * L + r₀.val = k := by
      simpa [j₀, r₀, r₀_val, mul_comm] using Nat.div_add_mod k L
    have hp_mem : (u, v) ∈ lexSliceBlock m q L j₀ := by
      refine mem_lexSliceBlock_iff.mpr ⟨r₀, ?_⟩
      rw [hk_eq]
      apply Prod.ext <;> apply Fin.ext
      · simpa [Fin.val_ofNat, k, Nat.add_mul_mod_self_right, mul_comm] using
          Nat.mod_eq_of_lt u.isLt
      · have hdiv : (v.val * m + u.val) / m = v.val := by
          rw [add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt u.isLt, zero_add]
        simp [k, hdiv]
    have hfilt : (lexSliceBlocks m q L).filter ({(u, v)} ⊆ ·) = {lexSliceBlock m q L j₀} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_lexSliceBlocks_iff.mpr ⟨j₀, hj₀_lt, rfl⟩,
          Finset.singleton_subset_iff.mpr hp_mem⟩, fun B hB ↦ ?_⟩
      rw [Finset.mem_filter, Finset.singleton_subset_iff] at hB
      rcases mem_lexSliceBlocks_iff.mp hB.1 with ⟨j, hj, rfl⟩
      rcases mem_lexSliceBlock_iff.mp hB.2 with ⟨r, hr⟩
      set k' : ℕ := j * L + r.val
      have hmq_mul : (m * q / L) * L = m * q := Nat.div_mul_cancel hdvd
      have hk'_lt : k' < m * q := by
        have hstep : j * L + L ≤ (m * q / L) * L := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right L (Nat.succ_le_of_lt hj)
        exact lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (j * L)) (hstep.trans_eq hmq_mul)
      have hdiv_lt : k' / m < q := Nat.div_lt_of_lt_mul (mul_comm m q ▸ hk'_lt)
      have hfst : k' % m = u.val := by
        simpa [Fin.ext_iff, Fin.val_ofNat, k'] using congrArg Prod.fst hr
      have hsnd : k' / m = v.val := by
        have hval := congrArg (fun p : Fin m × Fin q ↦ p.2.val) hr
        simpa [Fin.val_ofNat, k', Nat.mod_eq_of_lt hdiv_lt] using hval
      have hk'_eq : k' = k := by
        calc
          k' = m * (k' / m) + k' % m := (Nat.div_add_mod k' m).symm
          _ = k := by rw [hsnd, hfst]; dsimp [k]; ring
      have hj_eq : j = j₀ := by
        have hdiv' : k' / L = j := by
          rw [show k' = r.val + j * L by dsimp [k']; ring,
            Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt r.isLt, zero_add]
        rw [← hdiv', hk'_eq]
      rw [hj_eq]
    rw [hfilt, Finset.card_singleton]

/-- Complete characterization of `1`-`(m, q, L, 1)`-GDD existence for `1 ≤ L ≤ m` and `0 < q`:
a simple `1`-`(m, q, L, 1)`-GDD exists if and only if `L ∣ m * q`. -/
theorem exists_isTGDD_one_iff {m q L : ℕ} (hL : 1 ≤ L) (hLm : L ≤ m) (hq : 0 < q) :
    (∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD 1 m q L 1 Prod.fst) ↔ L ∣ m * q := by
  constructor
  · rintro ⟨B, hB⟩
    simpa [mul_comm] using hB.choose_dvd_pow_mul_choose (i := 0) (Nat.zero_le 1)
  · intro hdvd
    have hm_ne : NeZero m := ⟨by omega⟩
    have hq_ne : NeZero q := ⟨hq.ne'⟩
    exact ⟨lexSliceBlocks m q L, isTGDD_lexSliceBlocks hL hLm hdvd⟩

/-- Constructive base case for Mohácsy's theorem: when `L = t ≤ m`, complete transverse blocks
realize a simple `t-(m, q, t, 1)`-GDD for every `0 < q`. -/
theorem exists_isTGDD_same {m q t : ℕ} (hq : 0 < q) (htm : t ≤ m) :
    ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q t 1 Prod.fst :=
  ⟨completeTransverseBlocks m q t, isTGDD_completeTransverseBlocks hq htm⟩

end ConstructiveBaseCases

end BlockDesign

namespace Finset

section ConstructiveBaseCases

/-- Necessity divisibility for simple `t`-`(Γ, L, lam)`-designs. -/
theorem IsTDesign.choose_dvd_mul_choose_lt {V : Type*} [Fintype V] {t Γ L lam : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t Γ L lam) (htΓ : t ≤ Γ) {i : ℕ} (hi : i < t) :
    (L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i) :=
  hB.choose_dvd_mul_choose hi.le (hi.le.trans htΓ)

/-- Constructive base case for Keevash's theorem (`t = L`, `lam = 1`): `univ.powersetCard t` is a
simple `t-(Γ, t, 1)`-design for every `t ≤ Γ`. -/
theorem exists_isTDesign_same {Γ t : ℕ} (htΓ : t ≤ Γ) :
    ∃ B : Finset (Finset (Fin Γ)), B.IsTDesign t Γ t 1 := by
  refine ⟨(Finset.univ : Finset (Fin Γ)).powersetCard t, ?_⟩
  simpa using isTDesign_powersetCard_univ (V := Fin Γ) le_rfl (by simpa using htΓ)

/-- Constructive base case (Bose, 1939): for every `Γ % 6 = 3`, there exists a simple `2-(Γ, 3, 1)`
design on `Fin Γ`. -/
theorem exists_isTDesign_two_three_one_of_mod_six_eq_three {Γ : ℕ} (hΓ : Γ % 6 = 3) :
    ∃ B : Finset (Finset (Fin Γ)), B.IsTDesign 2 Γ 3 1 := by
  obtain ⟨B, hB⟩ := SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three hΓ
  exact ⟨B, SteinerTriple.isSteinerTriple_and_card_eq_iff_isBIBD.mp ⟨hB, Fintype.card_fin Γ⟩⟩

end ConstructiveBaseCases

section SharpnessCounterexamples

/-- Hypothesis-sharpness counterexample for `t < L ∨ lam = 1` in `keevash_exists_isTDesign`:
no simple `t-(Γ, t, lam)`-design exists when `t ≤ Γ` and `2 ≤ lam`. -/
theorem not_exists_isTDesign_same_two_le_lam {t Γ lam : ℕ} (htΓ : t ≤ Γ) (hlam : 2 ≤ lam) :
    ¬ ∃ B : Finset (Finset (Fin Γ)), B.IsTDesign t Γ t lam := by
  rintro ⟨B, hB⟩
  obtain ⟨T, -, hTcard⟩ :=
    Finset.exists_subset_card_eq (by simpa using htΓ : t ≤ (Finset.univ : Finset (Fin Γ)).card)
  have hfilt_sub : B.filter (T ⊆ ·) ⊆ {T} := fun β hβ ↦ by
    rw [Finset.mem_filter] at hβ
    rw [Finset.mem_singleton]
    exact (Finset.eq_of_subset_of_card_le hβ.2
      (by rw [hTcard, hB.card_block hβ.1])).symm
  have hcard : #(B.filter (T ⊆ ·)) ≤ 1 := (Finset.card_le_card hfilt_sub).trans (by simp)
  rw [hB.card_filter_subset_eq hTcard] at hcard
  omega

/-- The parameter triple `(t = 2, Γ = 16, L = 6, lam = 1)` satisfies both Keevash divisibility
conditions (`i < 2`). -/
theorem divisibility_two_sixteen_six_one :
    ∀ i < 2, (6 - i).choose (2 - i) ∣ 1 * (16 - i).choose (2 - i) := by
  intro i hi
  interval_cases i <;> decide

/-- Threshold-sharpness counterexample for `Γ > Γ₀`: `(t = 2, Γ = 16, L = 6, lam = 1)` satisfies
all divisibility conditions, yet no simple `2-(16, 6, 1)`-design exists. -/
theorem not_exists_isTDesign_two_sixteen_six_one :
    ¬ ∃ B : Finset (Finset (Fin 16)), B.IsTDesign 2 16 6 1 := by
  rintro ⟨B, hB⟩
  have hBcard : #B = 8 := by
    have hmul := hB.card_mul_choose_eq
    change #B * Nat.choose 6 2 = 1 * Nat.choose 16 2 at hmul
    have h62 : Nat.choose 6 2 = 15 := by decide
    have h162 : Nat.choose 16 2 = 120 := by decide
    rw [h62, h162] at hmul
    omega
  obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (by omega : 0 < #B)
  have hB₀_card : #B₀ = 6 := hB.card_block hB₀
  have hdeg : ∀ x ∈ B₀, #((B.erase B₀).filter (x ∈ ·)) = 2 := fun x hx ↦ by
    have hmul := hB.card_filter_subset_mul_choose_eq (S := {x}) (Finset.card_singleton x)
      (by decide)
    have hr' : #(B.filter ({x} ⊆ ·)) = 3 := by
      change #(B.filter ({x} ⊆ ·)) * Nat.choose 5 1 = 1 * Nat.choose 15 1 at hmul
      have h51 : Nat.choose 5 1 = 5 := by decide
      have h151 : Nat.choose 15 1 = 15 := by decide
      rw [h51, h151] at hmul
      omega
    have hr : #(B.filter (x ∈ ·)) = 3 := by
      simpa [Finset.singleton_subset_iff] using hr'
    have hfil_eq : B.filter (x ∈ ·) = insert B₀ ((B.erase B₀).filter (x ∈ ·)) := by
      ext β
      by_cases hEq : β = B₀
      · subst hEq; simp [hB₀, hx]
      · simp [hEq]
    have hnot : B₀ ∉ (B.erase B₀).filter (x ∈ ·) := by simp
    rw [hfil_eq, Finset.card_insert_of_notMem hnot] at hr
    omega
  have hdisj : (B₀ : Set (Fin 16)).PairwiseDisjoint fun x ↦ (B.erase B₀).filter (x ∈ ·) := by
    intro x hx y hy hxy
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro β hβ₁ hβ₂
    rw [Finset.mem_filter, Finset.mem_erase] at hβ₁ hβ₂
    have hsub1 : #(B.filter ({x, y} ⊆ ·)) = 1 :=
      hB.card_filter_subset_eq (Finset.card_pair hxy)
    have hmem₀ : B₀ ∈ B.filter ({x, y} ⊆ ·) := Finset.mem_filter.mpr
      ⟨hB₀, Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩⟩
    have hmem₁ : β ∈ B.filter ({x, y} ⊆ ·) :=
      Finset.mem_filter.mpr ⟨hβ₁.1.2, Finset.insert_subset_iff.mpr ⟨hβ₁.2,
        Finset.singleton_subset_iff.mpr hβ₂.2⟩⟩
    have heq := Finset.card_le_one.mp hsub1.le B₀ hmem₀ β hmem₁
    exact hβ₁.1.1 heq.symm
  have hunion_le : #(B₀.biUnion fun x ↦ (B.erase B₀).filter (x ∈ ·)) ≤ #(B.erase B₀) :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul,
    hB₀_card, Finset.card_erase_of_mem hB₀, hBcard] at hunion_le
  omega

end SharpnessCounterexamples

end Finset

namespace BlockDesign

section SharpnessCounterexamples

/-- The parameter tuple `(t = 2, m = 4, q = 2, L = 4)` satisfies both Mohácsy divisibility
conditions (`i < 2`). -/
theorem divisibility_four_two_four_one :
    ∀ i < 2, (4 - i).choose (2 - i) ∣ 2 ^ (2 - i) * (4 - i).choose (2 - i) := by
  intro i _
  exact dvd_mul_left _ _

/-- Threshold-sharpness counterexample for `q ≥ q₀`: `(t = 2, m = 4, q = 2, L = 4)` satisfies
all Mohácsy divisibility conditions, yet no simple `2-(4, 2, 4, 1)`-GDD exists (`q₀ > 2`). -/
theorem not_exists_isTGDD_four_two_four_one :
    ¬ ∃ B : Finset (Finset (Fin 4 × Fin 2)), B.IsTGDD 2 4 2 4 1 Prod.fst := by
  rintro ⟨B, hB⟩
  have hblk := (Finset.isTGDD_iff.mp hB).2.2.2.2.2.2.1
  have htrans := (Finset.isTGDD_iff.mp hB).2.2.2.2.2.2.2
  have hpair : ∀ p q : Fin 4 × Fin 2, p.1 ≠ q.1 →
      ∃! β : Finset (Fin 4 × Fin 2), β ∈ B ∧ p ∈ β ∧ q ∈ β := fun p q hpq ↦ by
    have hTinj : Set.InjOn Prod.fst (({p, q} : Finset (Fin 4 × Fin 2)) : Set (Fin 4 × Fin 2)) := by
      intro x hx y hy hfst
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact False.elim (hpq hfst)
      · exact False.elim (hpq hfst.symm)
      · rfl
    have hcnt := htrans {p, q} (Finset.card_pair (fun h ↦ hpq (congrArg Prod.fst h))) hTinj
    obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp hcnt
    have hmem : β ∈ B.filter ({p, q} ⊆ ·) := hβ ▸ Finset.mem_singleton_self β
    rw [Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hmem
    refine ⟨β, hmem, fun γ hγ ↦ ?_⟩
    have hγmem : γ ∈ B.filter ({p, q} ⊆ ·) :=
      Finset.mem_filter.mpr ⟨hγ.1, Finset.insert_subset_iff.mpr
        ⟨hγ.2.1, Finset.singleton_subset_iff.mpr hγ.2.2⟩⟩
    rwa [hβ, Finset.mem_singleton] at hγmem
  obtain ⟨B₀, ⟨hB₀, h00_B₀, h10_B₀⟩, _⟩ := hpair (0, 0) (1, 0) (by decide)
  obtain ⟨B₁, ⟨hB₁, h00_B₁, h11_B₁⟩, _⟩ := hpair (0, 0) (1, 1) (by decide)
  obtain ⟨B₂, ⟨hB₂, h01_B₂, _⟩, _⟩ := hpair (0, 1) (1, 0) (by decide)
  have hB₀₁ : B₀ ≠ B₁ := by
    intro h
    subst h
    have hinj := (hblk B₀ hB₀).2
    have heq := hinj h10_B₀ h11_B₁ rfl
    exact absurd (congrArg Prod.snd heq) (by decide)
  have hB₂₀ : B₂ ≠ B₀ := by
    intro h
    subst h
    have hinj := (hblk B₂ hB₀).2
    have heq := hinj h00_B₀ h01_B₂ rfl
    exact absurd (congrArg Prod.snd heq) (by decide)
  have hB₂₁ : B₂ ≠ B₁ := by
    intro h
    subst h
    have hinj := (hblk B₂ hB₁).2
    have heq := hinj h00_B₁ h01_B₂ rfl
    exact absurd (congrArg Prod.snd heq) (by decide)
  have hhit : ∀ {β : Finset (Fin 4 × Fin 2)}, β ∈ B → ∀ i : Fin 4, ∃ v : Fin 2, (i, v) ∈ β := by
    intro β hβ i
    have himg : β.image Prod.fst = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn (hblk β hβ).2, (hblk β hβ).1, Fintype.card_fin]
    have hi : i ∈ β.image Prod.fst := himg ▸ Finset.mem_univ i
    rcases Finset.mem_image.mp hi with ⟨⟨j, v⟩, hjβ, hj⟩
    dsimp at hj
    rw [← hj]
    exact ⟨v, hjβ⟩
  have hcover : ∀ p : Fin 4 × Fin 2, p.1 ≠ 0 → p ∈ B₀ ∨ p ∈ B₁ := fun ⟨i, v⟩ hi0 ↦ by
    obtain ⟨v₀, hv₀⟩ := hhit hB₀ i
    obtain ⟨v₁, hv₁⟩ := hhit hB₁ i
    have hv01 : v₀ ≠ v₁ := by
      intro heq
      subst heq
      exact hB₀₁ ((hpair (0, 0) (i, v₀) hi0.symm).unique ⟨hB₀, h00_B₀, hv₀⟩ ⟨hB₁, h00_B₁, hv₁⟩)
    fin_cases v <;> fin_cases v₀ <;> fin_cases v₁ <;>
      first | exact absurd rfl hv01 | exact Or.inl hv₀ | exact Or.inr hv₁
  let S : Finset (Fin 4 × Fin 2) := B₂.erase (0, 1)
  have hS_sub : S ⊆ B₀ ∪ B₁ := fun p hp ↦ by
    rw [Finset.mem_erase] at hp
    have hp0 : p.1 ≠ 0 := fun hfst ↦ hp.1 ((hblk B₂ hB₂).2 hp.2 h01_B₂ hfst)
    exact Finset.mem_union.mpr (hcover p hp0)
  have hS_card : S.card = 3 := by
    rw [Finset.card_erase_of_mem h01_B₂, (hblk B₂ hB₂).1]
  have hsum : (S ∩ B₀).card + (S ∩ B₁).card ≥ 3 := by
    have hunion : S = (S ∩ B₀) ∪ (S ∩ B₁) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hp ↦ by
        rcases Finset.mem_union.mp (hS_sub hp) with h0 | h1
        · exact Or.inl ⟨hp, h0⟩
        · exact Or.inr ⟨hp, h1⟩,
        by rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp⟩
    calc
      3 = S.card := hS_card.symm
      _ = ((S ∩ B₀) ∪ (S ∩ B₁)).card := congrArg Finset.card hunion
      _ ≤ (S ∩ B₀).card + (S ∩ B₁).card := Finset.card_union_le _ _
  have hle_one : ∀ {γ : Finset (Fin 4 × Fin 2)}, γ ∈ B → γ ≠ B₂ → (S ∩ γ).card ≤ 1 := by
    intro γ hγ hne
    by_contra hgt
    have h2 : 2 ≤ (S ∩ γ).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ γ).card)
    rw [Finset.mem_inter, Finset.mem_erase] at ha hb
    have hfst_ne : a.1 ≠ b.1 := fun hfst ↦
      hab ((hblk B₂ hB₂).2 ha.1.2 hb.1.2 hfst)
    exact hne ((hpair a b hfst_ne).unique ⟨hγ, ha.2, hb.2⟩ ⟨hB₂, ha.1.2, hb.1.2⟩)
  have hle0 := hle_one hB₀ hB₂₀.symm
  have hle1 := hle_one hB₁ hB₂₁.symm
  omega

end SharpnessCounterexamples

end BlockDesign

section Megatheorems

namespace Finset

/-- **Keevash / Glock–Kühn–Lo–Osthus Asymptotic Existence of `t`-Designs**: for any fixed integers
`1 ≤ t ≤ L` and `0 < lam` with `t < L ∨ lam = 1` (the simplicity requirement when `t = L`), there
exists a threshold `Γ₀ : ℕ` such that for all `Γ > Γ₀`, a simple `t-(Γ, L, lam)`-design on
`Fin Γ` exists if and only if `(L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i)` for all
`0 ≤ i < t`. -/
@[megatheorem_corollary]
theorem keevash_exists_isTDesign {t L lam : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hlam : 0 < lam)
    (hsimple : t < L ∨ lam = 1) :
    ∃ Γ₀ : ℕ, ∀ Γ > Γ₀,
      (∃ B : Finset (Finset (Fin Γ)), B.IsTDesign t Γ L lam) ↔
        ∀ i < t, (L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i) := by
  rcases htL.eq_or_lt with rfl | hlt
  · obtain rfl : lam = 1 := hsimple.resolve_left (lt_irrefl t)
    refine ⟨t, fun Γ hΓ ↦ ⟨fun ⟨B, hB⟩ i hi ↦ hB.choose_dvd_mul_choose_lt hΓ.le hi,
      fun _ ↦ exists_isTDesign_same hΓ.le⟩⟩
  · obtain ⟨v₀, hv₀⟩ := PaperLib.BlockDesign.exists_threshold_isTDesign_fin ht hlt hlam
    refine ⟨max v₀ L, fun Γ hΓ ↦ ?_⟩
    have hv₀_le : v₀ ≤ Γ := (le_max_left v₀ L).trans hΓ.le
    have hL_le : L ≤ Γ := (le_max_right v₀ L).trans hΓ.le
    exact ⟨fun ⟨B, hB⟩ i hi ↦ hB.choose_dvd_mul_choose_lt (htL.trans hL_le) hi,
      fun hdvd ↦ hv₀ hv₀_le ⟨htL, hL_le, hlam, hdvd⟩⟩

/-- **Keevash / GKLO Existence Direction**: for `1 ≤ t ≤ L`, `0 < lam`, `t < L ∨ lam = 1`, there
exists `Γ₀` such that every `Γ > Γ₀` satisfying the divisibility conditions admits a simple
`t-(Γ, L, lam)`-design on `Fin Γ`. -/
@[megatheorem_corollary]
theorem keevash_exists_isTDesign_of_dvd {t L lam : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hlam : 0 < lam)
    (hsimple : t < L ∨ lam = 1) :
    ∃ Γ₀ : ℕ, ∀ Γ > Γ₀,
      (∀ i < t, (L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i)) →
        ∃ B : Finset (Finset (Fin Γ)), B.IsTDesign t Γ L lam := by
  obtain ⟨Γ₀, hΓ₀⟩ := keevash_exists_isTDesign ht htL hlam hsimple
  exact ⟨Γ₀, fun Γ hΓ hdvd ↦ (hΓ₀ Γ hΓ).mpr hdvd⟩

/-- **Keevash / GKLO on Arbitrary Finite Ground Sets**: if `Fintype.card V = Γ > Γ₀` and the
divisibility conditions hold, then `V` admits a simple `t-(Γ, L, lam)`-design. -/
@[megatheorem_corollary]
theorem keevash_exists_isTDesign_of_card {t L lam : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hlam : 0 < lam)
    (hsimple : t < L ∨ lam = 1) :
    ∃ Γ₀ : ℕ, ∀ {V : Type*} [Fintype V] {Γ : ℕ}, Fintype.card V = Γ → Γ > Γ₀ →
      (∀ i < t, (L - i).choose (t - i) ∣ lam * (Γ - i).choose (t - i)) →
        ∃ B : Finset (Finset V), B.IsTDesign t Γ L lam := by
  obtain ⟨Γ₀, hΓ₀⟩ := keevash_exists_isTDesign_of_dvd ht htL hlam hsimple
  refine ⟨Γ₀, fun {V} _ {Γ} hcard hΓ hdvd ↦ ?_⟩
  obtain ⟨B, hB⟩ := hΓ₀ Γ hΓ hdvd
  let e : Fin Γ ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding, e.isTDesign_map hB⟩

/-- **Keevash / GKLO for Index `lam = 1`**: for any `1 ≤ t ≤ L`, simple `t-(Γ, L, 1)`-designs
exist for all sufficiently large `Γ` satisfying divisibility. -/
@[megatheorem_corollary]
theorem keevash_exists_isTDesign_one {t L : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) :
    ∃ Γ₀ : ℕ, ∀ Γ > Γ₀,
      (∃ B : Finset (Finset (Fin Γ)), B.IsTDesign t Γ L 1) ↔
        ∀ i < t, (L - i).choose (t - i) ∣ 1 * (Γ - i).choose (t - i) :=
  keevash_exists_isTDesign ht htL Nat.one_pos (Or.inr rfl)

/-- Steiner triple systems exist at all sufficiently large admissible orders.
The Bose and Skolem constructions in fact give threshold zero. -/
theorem exists_isTDesign_two_three_one_of_large :
    ∃ Γ₀ : ℕ, ∀ Γ > Γ₀, (Γ % 6 = 1 ∨ Γ % 6 = 3) →
      ∃ B : Finset (Finset (Fin Γ)), B.IsTDesign 2 Γ 3 1 := by
  refine ⟨0, fun Γ _ hmod ↦ ?_⟩
  obtain ⟨B, hB⟩ := SteinerTriple.exists_isSteinerTriple_fin_of_isAdmissibleOrder
    (SteinerTriple.isAdmissibleOrder_iff.mpr hmod)
  exact ⟨B, SteinerTriple.isSteinerTriple_and_card_eq_iff_isBIBD.mp ⟨hB, Fintype.card_fin Γ⟩⟩

end Finset

namespace BlockDesign

/-- **Mohácsy / Blanchard / Keevash–GKLO Asymptotic Existence of `t`-GDDs**: for any integers
`1 ≤ t ≤ L ≤ m`, there exists a threshold `q₀ > 0` such that for all `q ≥ q₀`, a simple group
divisible `t-(m, q, L, 1)`-design on `Fin m × Fin q` relative to `Prod.fst` exists if and only if
`(L - i).choose (t - i) ∣ q ^ (t - i) * (m - i).choose (t - i)` for all `0 ≤ i < t`. Deduced
from `PaperLib.BlockDesign.exists_threshold_isTGDD_fin` (for `t < L`) and
`BlockDesign.exists_isTGDD_same` (for `t = L`). -/
@[megatheorem_corollary]
theorem mohacsy_exists_isTGDD {t L m : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hLm : L ≤ m) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀,
      (∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q L 1 Prod.fst) ↔
        ∀ i < t, (L - i).choose (t - i) ∣ q ^ (t - i) * (m - i).choose (t - i) := by
  rcases htL.eq_or_lt with rfl | hlt
  · refine ⟨1, Nat.one_pos, fun q hq ↦ ⟨fun _ i _ ↦ ?_, fun _ ↦ ?_⟩⟩
    · simp
    · exact exists_isTGDD_same hq hLm
  · obtain ⟨N₀, hN₀⟩ := PaperLib.BlockDesign.exists_threshold_isTGDD_fin ht hlt le_rfl
    refine ⟨max N₀ 1, Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _), fun q hq ↦ ?_⟩
    constructor
    · rintro ⟨B, hB⟩ i hi
      simpa [one_mul] using hB.choose_dvd_pow_mul_choose hi.le
    · intro hdvd
      have hq1 : 1 ≤ q := le_trans (le_max_right _ _) hq
      have hN : N₀ ≤ m * q := by
        have hm1 : 1 ≤ m := by omega
        calc
          N₀ ≤ q := le_trans (le_max_left _ _) hq
          _ = 1 * q := (one_mul q).symm
          _ ≤ m * q := Nat.mul_le_mul_right q hm1
      exact hN₀ hLm hq1 hN fun i hi ↦ by simpa [one_mul] using hdvd i hi

/-- **Mohácsy Existence Direction**: for `1 ≤ t ≤ L ≤ m`, there exists `q₀ > 0` such that every
`q ≥ q₀` satisfying the divisibility conditions admits a simple `t-(m, q, L, 1)`-GDD on
`Fin m × Fin q`. -/
@[megatheorem_corollary]
theorem mohacsy_exists_isTGDD_of_dvd {t L m : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hLm : L ≤ m) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀,
      (∀ i < t, (L - i).choose (t - i) ∣ q ^ (t - i) * (m - i).choose (t - i)) →
        ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q L 1 Prod.fst := by
  obtain ⟨q₀, hq₀, hiff⟩ := mohacsy_exists_isTGDD ht htL hLm
  exact ⟨q₀, hq₀, fun q hq hdvd ↦ (hiff q hq).mpr hdvd⟩

/-- **Mohácsy Asymptotic Existence on Arbitrary Finite Partitions**: given `1 ≤ t ≤ L ≤ m`, there
exists `q₀ > 0` such that any finite partition `g : X → ι` with `|ι| = m` and uniform fiber size
`q ≥ q₀` satisfying the divisibility conditions admits a simple `t-(m, q, L, 1)`-GDD on `X`. -/
@[megatheorem_corollary]
theorem mohacsy_exists_isTGDD_of_fiber_card {t L m : ℕ} (ht : 1 ≤ t) (htL : t ≤ L)
    (hLm : L ≤ m) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
      (g : X → ι) {q : ℕ}, Fintype.card ι = m →
      (∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = q) →
      q ≥ q₀ →
      (∀ i < t, (L - i).choose (t - i) ∣ q ^ (t - i) * (m - i).choose (t - i)) →
        ∃ B : Finset (Finset X), B.IsTGDD t m q L 1 g := by
  obtain ⟨q₀, hq₀, hiff⟩ := mohacsy_exists_isTGDD_of_dvd ht htL hLm
  refine ⟨q₀, hq₀, fun {X} {ι} _ _ _ g {q} hm hfib hq hdvd ↦ ?_⟩
  exact (Finset.isTGDD_iff_exists_fin_prod hm hfib).mpr (hiff q hq hdvd)

/-- **Mohácsy Existence when `L.choose t ∣ q`**: whenever `t ≤ L ≤ m` and `q ≥ q₀` satisfies
`(L - i).choose (t - i) ∣ q ^ (t - i)` for all `i < t` (in particular when `L.factorial ∣ q`),
a `t-(m, q, L, 1)`-GDD exists. -/
@[megatheorem_corollary]
theorem mohacsy_exists_isTGDD_of_pow_dvd {t L m : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hLm : L ≤ m) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀,
      (∀ i < t, (L - i).choose (t - i) ∣ q ^ (t - i)) →
        ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q L 1 Prod.fst := by
  obtain ⟨q₀, hq₀, hiff⟩ := mohacsy_exists_isTGDD_of_dvd ht htL hLm
  exact ⟨q₀, hq₀, fun q hq hdvd ↦ hiff q hq fun i hi ↦ dvd_mul_of_dvd_left (hdvd i hi) _⟩

end BlockDesign

end Megatheorems

