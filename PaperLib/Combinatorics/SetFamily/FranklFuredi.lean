module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frankl–Füredi Forbidden-Intersection Bound for `(2h - 1)`-Uniform Set Families

This module proves the specialized Frankl–Füredi forbidden-intersection theorem: for every integer
`h ≥ 1`, there exists an explicit positive constant `C_h` (`C_1 = 1`) such that any
`(2h - 1)`-uniform finite family `𝒜` of subsets of a finite ground set `U` of size `m ≥ 2h - 1`
whose distinct members never intersect in `h - 1` elements satisfies `|𝒜| ≤ C_h m^{h - 1}`.
For `h ≥ 2`, this is the qualitative upper-bound specialization of Frankl–Füredi (1985),
Theorem 2.1, with uniformity `k = 2h - 1` and intersection parameters `l = l' = h - 1`.
The paper gives a constant depending only on `k`; the explicit `C_h` below is chosen by this
formalization's direct proof, not a numerical formula attributed to that paper. The `h = 1`
case is handled separately.

The proof is completely elementary and self-contained under standard Lean axioms:
1. **Base case `h = 1`**: distinct singletons are disjoint, so `|𝒜| ≤ 1`.
2. **Rainbow `k`-partite reduction (`h ≥ 2`, `k = 2h - 1`)**: double-counting `(c, f)` over
   `k`-colorings `c : Fin m → Fin k` and rainbow `k`-tuples `f : Fin k → Fin m` extracts a rainbow
   subfamily `ℱ₀` of size `|ℱ₀| ≥ |𝒜| / k^k` whose coordinate-agreement sets `I(f, g)` never have
   size `h - 1`.
3. **Iterative `2^k`-step sunflower-core pruning**: looping over all proper subsets `S ⊂ Fin k`,
   fibers lacking `k + 1` tuples pairwise disjoint outside `S` are pruned by pigeonhole to a
   single coordinate value outside `S`, retaining `|ℱ*| ≥ |ℱ₀| / (k^2)^{2^k}` tuples such that
   every nonempty intersection `⋂_{g ∈ 𝒯} I(f, g)` (`𝒯 ⊆ ℱ* \ {f}`) avoids size `h - 1`.
4. **Complement union-closure basis extraction**: passing to complements inside `Fin k` yields a
   union-closed family avoiding size `h`, which admits a hitting set `B_f ⊆ Fin k` of size
   `≤ h - 1`, injecting `ℱ*` into subsets of `Fin m` of size `≤ h - 1` (`≤ h · m^{h - 1}`).

## Main declarations

* `Finset.franklFurediNatConst`, `Finset.franklFurediConst`: explicit positive integer and real
  constants `C_h` with `C_1 = 1`.
* `Finset.franklFuredi_card_le_of_sized_inter_ne_one`: exact bound `|𝒜| ≤ 1` for `h = 1`.
* `Finset.card_le_franklFurediNatConst_mul_pow`,
  `Finset.franklFuredi_card_le_of_sized_inter_ne`,
  `Finset.exists_pos_franklFuredi_bound`: the specialized Frankl–Füredi upper bound.
* `Finset.exists_nontrivial_franklFuredi_witness_fin_four`: concrete attainment and maximality
  witness on `Fin 4` at `h = 2`.

## References

* Peter Frankl, Zoltán Füredi, *Forbidding just one intersection*, Journal of Combinatorial
  Theory, Series A **39** (1985), no. 2, 160–176, Theorem 2.1 and Section 5.
  DOI: `10.1016/0097-3165(85)90035-4`.
* Nader H. Bshouty, *Sharp Bounds for Graph-Codes Avoiding Complete Bipartite Differences*,
  arXiv:2610.35136 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. Explicit Frankl–Füredi Constants -/

/-- Explicit natural-number constant `C_h ≥ 1` (`C_1 = 1`) chosen in this formalization of the
specialized Frankl–Füredi forbidden-intersection bound, not a formula from Frankl–Füredi (1985). -/
@[expose] def franklFurediNatConst (h : ℕ) : ℕ :=
  if h ≤ 1 then 1
  else (2 * h - 1) ^ (2 * h - 1) * (2 * h - 1) ^ (2 * 2 ^ (2 * h - 1)) * h

theorem franklFurediNatConst_def (h : ℕ) :
    franklFurediNatConst h =
      if h ≤ 1 then 1
      else (2 * h - 1) ^ (2 * h - 1) * (2 * h - 1) ^ (2 * 2 ^ (2 * h - 1)) * h :=
  rfl

@[simp]
theorem franklFurediNatConst_one : franklFurediNatConst 1 = 1 :=
  rfl

theorem franklFurediNatConst_pos (h : ℕ) : 0 < franklFurediNatConst h := by
  rw [franklFurediNatConst_def]
  split_ifs with hh
  · omega
  · have h2 : 1 ≤ 2 * h - 1 := by omega
    have h0 : 0 < h := by omega
    positivity

/-- Real cast of the explicit positive constant `C_h > 0` (`C_1 = 1`) chosen by this
formalization of the specialized Frankl–Füredi bound. -/
@[expose] def franklFurediConst (h : ℕ) : ℝ :=
  (franklFurediNatConst h : ℝ)

theorem franklFurediConst_def (h : ℕ) :
    franklFurediConst h = (franklFurediNatConst h : ℝ) :=
  rfl

@[simp]
theorem franklFurediConst_one : franklFurediConst 1 = 1 := by
  simp [franklFurediConst]

theorem franklFurediConst_pos (h : ℕ) : 0 < franklFurediConst h := by
  rw [franklFurediConst_def]
  exact Nat.cast_pos.mpr (franklFurediNatConst_pos h)

/-! ### 2. Base Case `h = 1` -/

/-- For `h = 1`, any `1`-uniform finite set family whose distinct members never have intersection
size `0` (i.e., are never disjoint) has cardinality at most `1`. -/
theorem franklFuredi_card_le_of_sized_inter_ne_one {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} (hunif : ∀ A ∈ 𝒜, #A = 1)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → #(A ∩ B) ≠ 0) :
    #𝒜 ≤ 1 := by
  rw [Finset.card_le_one]
  intro A hA B hB
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hinter A hA B hB hne))
  rw [Finset.mem_inter] at hx
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hunif A hA)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hunif B hB)
  have hxa : x = a := by simpa [ha] using hx.1
  have hxb : x = b := by simpa [hb] using hx.2
  exact hne (by rw [ha, hb, ← hxa, ← hxb])

/-! ### 3. Private Combinatorial Helpers for `h ≥ 2` -/

private lemma exists_biUnion_card_add_card_eq_aux :
    ∀ (n : ℕ) {ι α : Type*} [Fintype ι] [DecidableEq α],
      Fintype.card ι = n → 1 ≤ n →
      ∀ (W : Finset α), #W ≤ n - 1 →
      ∀ (D : ι → Finset α), (∀ r, D r ⊆ W) →
      ∃ I : Finset ι, I.Nonempty ∧ #(I.biUnion D) + #I = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι α _ _ hcard hn W hW D hDW
    classical
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hW0 : #W = 0 := by omega
      rw [Finset.card_eq_zero] at hW0
      subst hW0
      have : Nonempty ι := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
      have hD0 : ∀ r, D r = ∅ := fun r ↦ Finset.subset_empty.mp (hDW r)
      have hbi0 : (Finset.univ : Finset ι).biUnion D = ∅ := by
        ext x
        simp [hD0]
      rw [hbi0, Finset.card_empty, Finset.card_univ, hcard]
    · have case_small_W : #W ≤ n - 2 →
          ∃ I : Finset ι, I.Nonempty ∧ #(I.biUnion D) + #I = n := by
        intro hWsmall
        by_cases hemp : ∃ r₀ : ι, D r₀ = ∅
        · obtain ⟨r₀, hr₀⟩ := hemp
          let R : Finset ι := Finset.univ.erase r₀
          have hRcard : Fintype.card ↥R = n - 1 := by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ r₀),
              Finset.card_univ, hcard]
          have hWle : #W ≤ (n - 1) - 1 := by omega
          obtain ⟨I₀, _, hI₀eq⟩ :=
            ih (n - 1) (by omega) hRcard (by omega) W hWle (fun r : ↥R ↦ D r.val)
              (fun r ↦ hDW r.val)
          refine ⟨insert r₀ (I₀.image Subtype.val), Finset.insert_nonempty _ _, ?_⟩
          have hr₀not : r₀ ∉ I₀.image Subtype.val := by
            simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
            intro x hx _ hxeq
            exact (Finset.mem_erase.mp hx).1 hxeq
          have hbi : (insert r₀ (I₀.image Subtype.val)).biUnion D =
              I₀.biUnion (fun r : ↥R ↦ D r.val) := by
            ext x
            simp [hr₀]
          rw [hbi, Finset.card_insert_of_notMem hr₀not,
            Finset.card_image_of_injective _ Subtype.val_injective]
          omega
        · push Not at hemp
          obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
          have hd₀pos : 1 ≤ #(D r₀) := Finset.card_pos.mpr (hemp r₀)
          have hd₀le : #(D r₀) ≤ n - 2 := le_trans (Finset.card_le_card (hDW r₀)) hWsmall
          set k : ℕ := n - 1 - #(D r₀) with hk_def
          have hk1 : 1 ≤ k := by omega
          have hkn : k < n := by omega
          have hRle : k ≤ #(Finset.univ.erase r₀) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, hcard]
            omega
          obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq hRle
          have hr₀notR' : r₀ ∉ R' := fun h ↦ (Finset.mem_erase.mp (hR'sub h)).1 rfl
          let W' : Finset α := W \ D r₀
          have hW'le : #W' ≤ k - 1 := by
            rw [Finset.card_sdiff_of_subset (hDW r₀)]
            omega
          have hR'fintype : Fintype.card ↥R' = k := by rw [Fintype.card_coe, hR'card]
          obtain ⟨I₀, _, hI₀eq⟩ :=
            ih k hkn hR'fintype hk1 W' hW'le (fun r : ↥R' ↦ D r.val \ D r₀)
              (fun r ↦ Finset.sdiff_subset_sdiff (hDW r.val) Subset.rfl)
          refine ⟨insert r₀ (I₀.image Subtype.val), Finset.insert_nonempty _ _, ?_⟩
          have hr₀not : r₀ ∉ I₀.image Subtype.val := by
            simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
            intro x hx _ hxeq
            exact hr₀notR' (hxeq ▸ hx)
          have hbi : (insert r₀ (I₀.image Subtype.val)).biUnion D =
              D r₀ ∪ I₀.biUnion (fun r : ↥R' ↦ D r.val \ D r₀) := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Subtype.exists,
              Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨r, rfl | ⟨y, hyR', hyI₀, rfl⟩, hxr⟩
              · exact Or.inl hxr
              · by_cases h0 : x ∈ D r₀
                · exact Or.inl h0
                · exact Or.inr ⟨y, hyR', hyI₀, hxr, h0⟩
            · rintro (h0 | ⟨y, hyR', hyI₀, hxy, _⟩)
              · exact ⟨r₀, Or.inl rfl, h0⟩
              · exact ⟨y, Or.inr ⟨y, hyR', hyI₀, rfl⟩, hxy⟩
          have hdisj : Disjoint (D r₀) (I₀.biUnion (fun r : ↥R' ↦ D r.val \ D r₀)) := by
            rw [Finset.disjoint_left]
            intro x hx0 hxbi
            rw [Finset.mem_biUnion] at hxbi
            obtain ⟨y, _, hxy⟩ := hxbi
            exact (Finset.mem_sdiff.mp hxy).2 hx0
          rw [hbi, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hr₀not,
            Finset.card_image_of_injective _ Subtype.val_injective]
          clear * - hI₀eq hd₀pos hd₀le hn2
          omega
      rcases lt_or_eq_of_le hW with hWlt | hWeq
      · exact case_small_W (by omega)
      · by_cases hfull : ∃ r₀ : ι, #(D r₀) = n - 1
        · obtain ⟨r₀, hr₀⟩ := hfull
          refine ⟨{r₀}, Finset.singleton_nonempty r₀, ?_⟩
          have hbi1 : ({r₀} : Finset ι).biUnion D = D r₀ := by ext x; simp
          rw [hbi1, Finset.card_singleton, hr₀]
          clear * - hn2
          omega
        · push Not at hfull
          have hDle : ∀ r : ι, #(D r) ≤ n - 2 := by
            intro r
            have := Finset.card_le_card (hDW r)
            have := hfull r
            omega
          by_cases hcommon : ∃ w₀ ∈ W, ∀ r : ι, w₀ ∈ D r
          · obtain ⟨w₀, hw₀W, hw₀all⟩ := hcommon
            obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
            let R : Finset ι := Finset.univ.erase r₀
            have hRcard : Fintype.card ↥R = n - 1 := by
              rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ r₀),
                Finset.card_univ, hcard]
            let W' : Finset α := W.erase w₀
            have hW'le : #W' ≤ (n - 1) - 1 := by
              rw [Finset.card_erase_of_mem hw₀W, hWeq]
            obtain ⟨I₀, hI₀ne, hI₀eq⟩ :=
              ih (n - 1) (by omega) hRcard (by omega) W' hW'le
                (fun r : ↥R ↦ (D r.val).erase w₀)
                (fun r ↦ Finset.erase_subset_erase w₀ (hDW r.val))
            refine ⟨I₀.image Subtype.val, hI₀ne.image Subtype.val, ?_⟩
            obtain ⟨r₁, hr₁⟩ := hI₀ne
            have hw₀bi : w₀ ∈ (I₀.image Subtype.val).biUnion D :=
              Finset.mem_biUnion.mpr ⟨r₁.val, Finset.mem_image_of_mem _ hr₁, hw₀all r₁.val⟩
            have herase : ((I₀.image Subtype.val).biUnion D).erase w₀ =
                I₀.biUnion (fun r : ↥R ↦ (D r.val).erase w₀) := by
              ext x
              simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image, Subtype.exists]
              constructor
              · rintro ⟨hxne, r, ⟨y, hyR, hyI₀, rfl⟩, hxr⟩
                exact ⟨y, hyR, hyI₀, hxne, hxr⟩
              · rintro ⟨y, hyR, hyI₀, hxne, hxy⟩
                exact ⟨hxne, y, ⟨y, hyR, hyI₀, rfl⟩, hxy⟩
            have hcs : #((I₀.image Subtype.val).biUnion D) =
                #(I₀.biUnion (fun r : ↥R ↦ (D r.val).erase w₀)) + 1 := by
              rw [← herase, Finset.card_erase_add_one hw₀bi]
            rw [hcs, Finset.card_image_of_injective _ Subtype.val_injective]
            clear * - hI₀eq hn2
            omega
          · push Not at hcommon
            let S : Finset ι → α → Finset ι := fun U w ↦ U.filter (fun r ↦ w ∉ D r)
            have hSw_pos : ∀ w ∈ W, 0 < #(S Finset.univ w) := by
              intro w hw
              obtain ⟨r, hr⟩ := hcommon w hw
              exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
            have hL : ∑ r : ι, ∑ _w ∈ W \ D r, (1 : ℚ) / ((n - 1 - #(D r) : ℕ) : ℚ) = n := by
              have hterm : ∀ r : ι,
                  ∑ _w ∈ W \ D r, (1 : ℚ) / ((n - 1 - #(D r) : ℕ) : ℚ) = 1 := by
                intro r
                rw [Finset.sum_const, Finset.card_sdiff_of_subset (hDW r), hWeq, nsmul_eq_mul,
                  mul_one_div_cancel]
                exact Nat.cast_ne_zero.mpr (by have := hDle r; omega)
              rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_const, Finset.card_univ,
                hcard, nsmul_eq_mul, mul_one]
            have hR : ∑ w ∈ W, ∑ _r ∈ S Finset.univ w,
                (1 : ℚ) / ((#(S Finset.univ w) : ℕ) : ℚ) = n - 1 := by
              have hterm : ∀ w ∈ W, ∑ _r ∈ S Finset.univ w,
                  (1 : ℚ) / ((#(S Finset.univ w) : ℕ) : ℚ) = 1 := by
                intro w hw
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel]
                exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hSw_pos w hw))
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, hWeq, nsmul_eq_mul, mul_one,
                Nat.cast_sub (by omega), Nat.cast_one]
            let E : Finset (ι × α) := (Finset.univ ×ˢ W).filter (fun p ↦ p.2 ∉ D p.1)
            have hE_left : E = (Finset.univ : Finset ι).biUnion
                (fun r ↦ (W \ D r).image (fun w ↦ (r, w))) := by
              ext ⟨r, w⟩
              simp [E]
            have hE_right : E = W.biUnion
                (fun w ↦ (S Finset.univ w).image (fun r ↦ (r, w))) := by
              ext ⟨r, w⟩
              simp [E, S, and_comm]
            have hLE : ∑ p ∈ E, (1 : ℚ) / ((n - 1 - #(D p.1) : ℕ) : ℚ) = n := by
              rw [hE_left, Finset.sum_biUnion]
              · rw [← hL]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.sum_image]
                intro w₁ _ w₂ _ h
                exact (Prod.mk.inj h).2
              · intro r₁ _ r₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro p hp₁ hp₂
                obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hp₁
                obtain ⟨w₂, _, h⟩ := Finset.mem_image.mp hp₂
                exact hne (Prod.mk.inj h).1.symm
            have hRE : ∑ p ∈ E, (1 : ℚ) / ((#(S Finset.univ p.2) : ℕ) : ℚ) = n - 1 := by
              rw [hE_right, Finset.sum_biUnion]
              · rw [← hR]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [Finset.sum_image]
                intro r₁ _ r₂ _ h
                exact (Prod.mk.inj h).1
              · intro w₁ _ w₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro p hp₁ hp₂
                obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hp₁
                obtain ⟨r₂, _, h⟩ := Finset.mem_image.mp hp₂
                exact hne (Prod.mk.inj h).2.symm
            have hex : ∃ p ∈ E, n - 1 - #(D p.1) < #(S Finset.univ p.2) := by
              by_contra hall
              push Not at hall
              have hle : ∑ p ∈ E, (1 : ℚ) / ((n - 1 - #(D p.1) : ℕ) : ℚ) ≤
                  ∑ p ∈ E, (1 : ℚ) / ((#(S Finset.univ p.2) : ℕ) : ℚ) := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                have hpW : p.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
                have hpos : (0 : ℚ) < ((#(S Finset.univ p.2) : ℕ) : ℚ) :=
                  Nat.cast_pos.mpr (hSw_pos p.2 hpW)
                exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (hall p hp))
              linarith
            obtain ⟨⟨r₀, w₀⟩, hpE, hlt⟩ := hex
            simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and] at hpE
            obtain ⟨hw₀W, hw₀not⟩ := hpE
            set k : ℕ := n - 1 - #(D r₀) with hk_def
            have hk1 : 1 ≤ k := by have := hDle r₀; omega
            have hkn : k < n := by omega
            let Cand : Finset ι := (Finset.univ.erase r₀).filter (fun r ↦ w₀ ∉ D r)
            have hCand : k ≤ #Cand := by
              have hsub : (S Finset.univ w₀).erase r₀ ⊆ Cand := by
                intro r hr
                simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hr
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr.1, Finset.mem_univ r⟩, hr.2⟩
              have hr₀S : r₀ ∈ S Finset.univ w₀ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hw₀not⟩
              have hcs := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hr₀S] at hcs
              dsimp only at hlt
              omega
            obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq hCand
            have hr₀notR' : r₀ ∉ R' :=
              fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp (hR'sub h)).1).1 rfl
            have hw₀notR' : ∀ r ∈ R', w₀ ∉ D r :=
              fun r hr ↦ (Finset.mem_filter.mp (hR'sub hr)).2
            let W' : Finset α := (W \ D r₀).erase w₀
            have hW'le : #W' ≤ k - 1 := by
              have hw₀mem : w₀ ∈ W \ D r₀ := Finset.mem_sdiff.mpr ⟨hw₀W, hw₀not⟩
              rw [Finset.card_erase_of_mem hw₀mem, Finset.card_sdiff_of_subset (hDW r₀), hWeq]
            have hR'fintype : Fintype.card ↥R' = k := by rw [Fintype.card_coe, hR'card]
            have hEsub : ∀ r : ↥R', D r.val \ D r₀ ⊆ W' := by
              intro r x hx
              rw [Finset.mem_sdiff] at hx
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨hDW r.val hx.1, hx.2⟩⟩
              rintro rfl
              exact hw₀notR' r.val r.property hx.1
            obtain ⟨I₀, _, hI₀eq⟩ :=
              ih k hkn hR'fintype hk1 W' hW'le (fun r : ↥R' ↦ D r.val \ D r₀) hEsub
            refine ⟨insert r₀ (I₀.image Subtype.val), Finset.insert_nonempty _ _, ?_⟩
            have hr₀not : r₀ ∉ I₀.image Subtype.val := by
              simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
              intro x hx _ hxeq
              exact hr₀notR' (hxeq ▸ hx)
            have hbi : (insert r₀ (I₀.image Subtype.val)).biUnion D =
                D r₀ ∪ I₀.biUnion (fun r : ↥R' ↦ D r.val \ D r₀) := by
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Subtype.exists,
                Finset.mem_union, Finset.mem_sdiff]
              constructor
              · rintro ⟨r, rfl | ⟨y, hyR', hyI₀, rfl⟩, hxr⟩
                · exact Or.inl hxr
                · by_cases h0 : x ∈ D r₀
                  · exact Or.inl h0
                  · exact Or.inr ⟨y, hyR', hyI₀, hxr, h0⟩
              · rintro (h0 | ⟨y, hyR', hyI₀, hxy, _⟩)
                · exact ⟨r₀, Or.inl rfl, h0⟩
                · exact ⟨y, Or.inr ⟨y, hyR', hyI₀, rfl⟩, hxy⟩
            have hdisj : Disjoint (D r₀) (I₀.biUnion (fun r : ↥R' ↦ D r.val \ D r₀)) := by
              rw [Finset.disjoint_left]
              intro x hx0 hxbi
              rw [Finset.mem_biUnion] at hxbi
              obtain ⟨y, _, hxy⟩ := hxbi
              exact (Finset.mem_sdiff.mp hxy).2 hx0
            rw [hbi, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hr₀not,
              Finset.card_image_of_injective _ Subtype.val_injective]
            omega

private def agreeSet {k m : ℕ} (f g : Fin k → Fin m) : Finset (Fin k) :=
  Finset.univ.filter (fun i ↦ f i = g i)

private def DisjointOutside {k m : ℕ} (S : Finset (Fin k)) (f g : Fin k → Fin m) : Prop :=
  ∀ j : Fin k, j ∉ S → f j ≠ g j

private noncomputable def pruneFiber {k m : ℕ} (S : Finset (Fin k))
    (F : Finset (Fin k → Fin m)) : Finset (Fin k → Fin m) := by
  classical
  exact if ∃ ℋ ⊆ F, #ℋ = k + 1 ∧ ∀ f ∈ ℋ, ∀ g ∈ ℋ, f ≠ g → DisjointOutside S f g then F
  else
    let Pairs := (F ×ˢ (Finset.univ \ S)).image (fun p : (Fin k → Fin m) × Fin k ↦
      F.filter (fun f ↦ f p.2 = p.1 p.2))
    if hP : Pairs.Nonempty then
      (Finset.exists_max_image Pairs Finset.card hP).choose
    else ∅

private lemma pruneFiber_subset {k m : ℕ} (S : Finset (Fin k)) (F : Finset (Fin k → Fin m)) :
    pruneFiber S F ⊆ F := by
  classical
  rw [pruneFiber]
  by_cases h1 : ∃ ℋ ⊆ F, #ℋ = k + 1 ∧ ∀ f ∈ ℋ, ∀ g ∈ ℋ, f ≠ g → DisjointOutside S f g
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    set Pairs := (F ×ˢ (Finset.univ \ S)).image (fun p : (Fin k → Fin m) × Fin k ↦
      F.filter (fun f ↦ f p.2 = p.1 p.2))
    by_cases hP : Pairs.Nonempty
    · rw [dite_eq_left hP]
      have hmem := (Finset.exists_max_image Pairs Finset.card hP).choose_spec.1
      rw [Finset.mem_image] at hmem
      obtain ⟨⟨h₀, j₀⟩, _, hBeq⟩ := hmem
      rw [← hBeq]
      exact Finset.filter_subset _ F
    · rw [dite_eq_right hP]
      exact Finset.empty_subset F

private lemma card_le_mul_pruneFiber {k m : ℕ} (hk : 1 ≤ k) {S : Finset (Fin k)}
    (hS : S ≠ Finset.univ) (F : Finset (Fin k → Fin m)) :
    #F ≤ k ^ 2 * #(pruneFiber S F) := by
  classical
  rw [pruneFiber]
  by_cases h1 : ∃ ℋ ⊆ F, #ℋ = k + 1 ∧ ∀ f ∈ ℋ, ∀ g ∈ ℋ, f ≠ g → DisjointOutside S f g
  · rw [ite_eq_left h1]
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    calc #F = 1 * #F := (one_mul _).symm
      _ ≤ k ^ 2 * #F := Nat.mul_le_mul_right _ hk2
  · rw [ite_eq_right h1]
    set Pairs := (F ×ˢ (Finset.univ \ S)).image (fun p : (Fin k → Fin m) × Fin k ↦
      F.filter (fun f ↦ f p.2 = p.1 p.2))
    by_cases hP : Pairs.Nonempty
    · rw [dite_eq_left hP]
      set B := (Finset.exists_max_image Pairs Finset.card hP).choose
      have hBspec := (Finset.exists_max_image Pairs Finset.card hP).choose_spec
      have hSuniv : (Finset.univ \ S).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        apply hS
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [hemp] at this
        exact Finset.notMem_empty x this
      let Indep := F.powerset.filter (fun ℋ ↦ ∀ f ∈ ℋ, ∀ g ∈ ℋ, f ≠ g → DisjointOutside S f g)
      have hIndep : Indep.Nonempty := by
        refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset F, ?_⟩⟩
        intro f hf; exact False.elim (Finset.notMem_empty f hf)
      obtain ⟨ℋ, hℋmem, hℋmax⟩ := Finset.exists_max_image Indep Finset.card hIndep
      rw [Finset.mem_filter, Finset.mem_powerset] at hℋmem
      obtain ⟨hℋsub, hℋdisj⟩ := hℋmem
      have hℋlt : #ℋ ≤ k := by
        by_contra hge
        have hle : k + 1 ≤ #ℋ := by omega
        obtain ⟨ℋ', hℋ'sub, hℋ'card⟩ := Finset.exists_subset_card_eq hle
        apply h1
        exact ⟨ℋ', hℋ'sub.trans hℋsub, hℋ'card,
          fun f hf g hg hfg ↦ hℋdisj f (hℋ'sub hf) g (hℋ'sub hg) hfg⟩
      have hcover : F ⊆ (ℋ ×ˢ (Finset.univ \ S)).biUnion
          (fun p ↦ F.filter (fun f ↦ f p.2 = p.1 p.2)) := by
        intro f hf
        by_cases hfℋ : f ∈ ℋ
        · obtain ⟨j₀, hj₀⟩ := hSuniv
          exact Finset.mem_biUnion.mpr ⟨(f, j₀), Finset.mem_product.mpr ⟨hfℋ, hj₀⟩,
            Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
        · have hnot : ¬ (∀ a ∈ insert f ℋ, ∀ b ∈ insert f ℋ, a ≠ b → DisjointOutside S a b) := by
            intro hind
            have hins : insert f ℋ ∈ Indep :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hf hℋsub), hind⟩
            have := hℋmax (insert f ℋ) hins
            rw [Finset.card_insert_of_notMem hfℋ] at this
            omega
          push Not at hnot
          obtain ⟨a, ha, b, hb, hab, heq⟩ := hnot
          obtain ⟨j₀, hj₀, hfeq⟩ := by simpa [DisjointOutside] using heq
          rcases Finset.mem_insert.mp ha with rfl | haℋ <;>
            rcases Finset.mem_insert.mp hb with rfl | hbℋ
          · exact False.elim (hab rfl)
          · exact Finset.mem_biUnion.mpr ⟨(b, j₀),
              Finset.mem_product.mpr ⟨hbℋ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩,
              Finset.mem_filter.mpr ⟨hf, hfeq⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨(a, j₀),
              Finset.mem_product.mpr ⟨haℋ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩,
              Finset.mem_filter.mpr ⟨hf, hfeq.symm⟩⟩
          · exact False.elim (hℋdisj a haℋ b hbℋ hab j₀ hj₀ hfeq)
      calc #F
          ≤ #((ℋ ×ˢ (Finset.univ \ S)).biUnion
              (fun p ↦ F.filter (fun f ↦ f p.2 = p.1 p.2))) := Finset.card_le_card hcover
        _ ≤ ∑ p ∈ ℋ ×ˢ (Finset.univ \ S), #(F.filter (fun f ↦ f p.2 = p.1 p.2)) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ ℋ ×ˢ (Finset.univ \ S), #B := by
            refine Finset.sum_le_sum fun p hp ↦ hBspec.2 _ (Finset.mem_image_of_mem _ ?_)
            exact Finset.mem_product.mpr
              ⟨hℋsub (Finset.mem_product.mp hp).1, (Finset.mem_product.mp hp).2⟩
        _ = #(ℋ ×ˢ (Finset.univ \ S)) * #B := by rw [Finset.sum_const, smul_eq_mul]
        _ = (#ℋ * #(Finset.univ \ S)) * #B := by rw [Finset.card_product]
        _ ≤ (k * k) * #B := by
            refine Nat.mul_le_mul_right #B (Nat.mul_le_mul hℋlt ?_)
            exact le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
        _ = k ^ 2 * #B := by ring
    · have hFempty : F = ∅ := by
        by_contra hFne
        change F ≠ ∅ at hFne
        rw [Finset.ne_empty_iff_nonempty] at hFne
        have hSuniv : (Finset.univ \ S).Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hemp
          apply hS
          ext x
          simp only [Finset.mem_univ, iff_true]
          by_contra hx
          have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [hemp] at this
          exact Finset.notMem_empty x this
        exact hP ((hFne.product hSuniv).image _)
      subst hFempty
      simp

private lemma pruneFiber_witness_of_avoid {k m : ℕ} {S : Finset (Fin k)}
    {F : Finset (Fin k → Fin m)} {f : Fin k → Fin m} (hf : f ∈ pruneFiber S F)
    {𝒯 : Finset (Fin k → Fin m)} (h𝒯sub : 𝒯 ⊆ pruneFiber S F)
    (hSeq : ∀ j : Fin k, j ∉ S → ∃ g ∈ 𝒯, j ∉ agreeSet f g) :
    ∃ ℋ ⊆ F, #ℋ = k + 1 ∧ ∀ a ∈ ℋ, ∀ b ∈ ℋ, a ≠ b → DisjointOutside S a b := by
  classical
  by_contra hno
  rw [pruneFiber, ite_eq_right hno] at hf h𝒯sub
  set Pairs := (F ×ˢ (Finset.univ \ S)).image (fun p : (Fin k → Fin m) × Fin k ↦
    F.filter (fun g ↦ g p.2 = p.1 p.2))
  by_cases hP : Pairs.Nonempty
  · rw [dite_eq_left hP] at hf h𝒯sub
    have hmem := (Finset.exists_max_image Pairs Finset.card hP).choose_spec.1
    rw [Finset.mem_image] at hmem
    obtain ⟨⟨h₀, j₀⟩, hp₀, hBeq⟩ := hmem
    have hj₀notS : j₀ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₀).2).2
    rw [← hBeq] at hf h𝒯sub
    have hfj₀ : f j₀ = h₀ j₀ := (Finset.mem_filter.mp hf).2
    obtain ⟨g₁, hg₁, hj₁⟩ := hSeq j₀ hj₀notS
    have hgj₀ : g₁ j₀ = h₀ j₀ := (Finset.mem_filter.mp (h𝒯sub hg₁)).2
    exact hj₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hfj₀.trans hgj₀.symm⟩)
  · rw [dite_eq_right hP] at hf
    exact Finset.notMem_empty f hf

private def res {k m : ℕ} (S : Finset (Fin k)) (f : Fin k → Fin m) : Fin k → Option (Fin m) :=
  fun i ↦ if i ∈ S then some (f i) else none

private lemma res_eq_iff {k m : ℕ} {S : Finset (Fin k)} {f g : Fin k → Fin m} :
    res S f = res S g ↔ S ⊆ agreeSet f g := by
  constructor
  · intro h i hi
    have := congr_fun h i
    simp only [res, hi, ite_true, Option.some.injEq] at this
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, this⟩
  · intro h
    ext i
    by_cases hi : i ∈ S
    · have := (Finset.mem_filter.mp (h hi)).2
      simp [res, hi, this]
    · simp [res, hi]

private noncomputable def pruneStep {k m : ℕ} (S : Finset (Fin k))
    (𝒢 : Finset (Fin k → Fin m)) : Finset (Fin k → Fin m) :=
  (𝒢.image (res S)).biUnion (fun z ↦ pruneFiber S (𝒢.filter (fun f ↦ res S f = z)))

private lemma pruneStep_subset {k m : ℕ} (S : Finset (Fin k)) (𝒢 : Finset (Fin k → Fin m)) :
    pruneStep S 𝒢 ⊆ 𝒢 := by
  intro f hf
  rw [pruneStep, Finset.mem_biUnion] at hf
  obtain ⟨z, _, hfz⟩ := hf
  exact (Finset.mem_filter.mp (pruneFiber_subset S _ hfz)).1

private lemma card_le_mul_pruneStep {k m : ℕ} (hk : 1 ≤ k) {S : Finset (Fin k)}
    (hS : S ≠ Finset.univ) (𝒢 : Finset (Fin k → Fin m)) :
    #𝒢 ≤ k ^ 2 * #(pruneStep S 𝒢) := by
  let F : (Fin k → Option (Fin m)) → Finset (Fin k → Fin m) :=
    fun z ↦ 𝒢.filter (fun f ↦ res S f = z)
  have hdisj : Set.PairwiseDisjoint ↑(𝒢.image (res S)) (fun z ↦ pruneFiber S (F z)) := by
    intro z₁ _ z₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have h1 := (Finset.mem_filter.mp (pruneFiber_subset S _ hf₁)).2
    have h2 := (Finset.mem_filter.mp (pruneFiber_subset S _ hf₂)).2
    exact hne (h1.symm.trans h2)
  rw [pruneStep, Finset.card_biUnion hdisj, Finset.mul_sum]
  have hfib : #𝒢 = ∑ z ∈ 𝒢.image (res S), #(F z) :=
    Finset.card_eq_sum_card_fiberwise (fun f hf ↦ Finset.mem_image_of_mem (res S) hf)
  rw [hfib]
  exact Finset.sum_le_sum fun z _ ↦ card_le_mul_pruneFiber hk hS (F z)

private lemma pruneStep_avoid {k m : ℕ} {S : Finset (Fin k)} {𝒢 : Finset (Fin k → Fin m)}
    {f : Fin k → Fin m} (hf : f ∈ pruneStep S 𝒢) {𝒯 : Finset (Fin k → Fin m)}
    (h𝒯ne : ∃ g ∈ 𝒯, g ≠ f) (h𝒯sub : 𝒯 ⊆ pruneStep S 𝒢)
    (hS : S = Finset.univ \ (𝒯.sup fun g ↦ Finset.univ \ agreeSet f g)) :
    ∃ gStar ∈ 𝒢, gStar ≠ f ∧ agreeSet f gStar = S := by
  let F : (Fin k → Option (Fin m)) → Finset (Fin k → Fin m) :=
    fun z ↦ 𝒢.filter (fun x ↦ res S x = z)
  have hSsub : ∀ g ∈ 𝒯, S ⊆ agreeSet f g := by
    intro g hg i hi
    rw [hS, Finset.mem_sdiff] at hi
    by_contra hnot
    apply hi.2
    exact Finset.mem_sup.mpr ⟨g, hg, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩⟩
  have hSeq : ∀ j : Fin k, j ∉ S → ∃ g ∈ 𝒯, j ∉ agreeSet f g := by
    intro j hj
    rw [hS, Finset.mem_sdiff] at hj
    have hjmem : j ∈ 𝒯.sup fun g ↦ Finset.univ \ agreeSet f g := by
      by_contra hnot
      exact hj ⟨Finset.mem_univ j, hnot⟩
    obtain ⟨g, hg, hjg⟩ := Finset.mem_sup.mp hjmem
    exact ⟨g, hg, (Finset.mem_sdiff.mp hjg).2⟩
  rw [pruneStep, Finset.mem_biUnion] at hf
  obtain ⟨z₀, _, hfz₀⟩ := hf
  have hresf : res S f = z₀ := (Finset.mem_filter.mp (pruneFiber_subset S _ hfz₀)).2
  have h𝒯fib : 𝒯 ⊆ pruneFiber S (F z₀) := by
    intro g hg
    have hg' := h𝒯sub hg
    rw [pruneStep, Finset.mem_biUnion] at hg'
    obtain ⟨z₁, _, hgz₁⟩ := hg'
    have hresg : res S g = z₁ := (Finset.mem_filter.mp (pruneFiber_subset S _ hgz₁)).2
    have heqz : z₁ = z₀ := by
      rw [← hresg, ← hresf]
      exact (res_eq_iff.mpr (hSsub g hg)).symm
    exact heqz ▸ hgz₁
  obtain ⟨ℋ, hℋsub, hℋcard, hℋdisj⟩ := pruneFiber_witness_of_avoid hfz₀ h𝒯fib hSeq
  have hbad_card : ∀ j ∈ Finset.univ \ S, #(ℋ.filter (fun a ↦ a j = f j)) ≤ 1 := by
    intro j hj
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hℋdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
      j (Finset.mem_sdiff.mp hj).2
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  let Bad := (Finset.univ \ S).biUnion (fun j ↦ ℋ.filter (fun a ↦ a j = f j))
  have hBadle : #Bad ≤ k := by
    calc #Bad
        ≤ ∑ j ∈ Finset.univ \ S, #(ℋ.filter (fun a ↦ a j = f j)) := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ \ S, 1 := Finset.sum_le_sum hbad_card
      _ = #(Finset.univ \ S) := by simp
      _ ≤ #(Finset.univ : Finset (Fin k)) := Finset.card_le_card Finset.sdiff_subset
      _ = k := Fintype.card_fin k
  have hdiff : (ℋ \ Bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : ℋ ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨gStar, hgStar⟩ := hdiff
  rw [Finset.mem_sdiff] at hgStar
  obtain ⟨hgStarℋ, hgStarNotBad⟩ := hgStar
  have hgStarMem : gStar ∈ F z₀ := hℋsub hgStarℋ
  have hgStar𝒢 : gStar ∈ 𝒢 := (Finset.mem_filter.mp hgStarMem).1
  have hresGStar : res S gStar = res S f := (Finset.mem_filter.mp hgStarMem).2.trans hresf.symm
  have hagree : agreeSet f gStar = S := by
    ext j
    by_cases hj : j ∈ S
    · simp only [hj, iff_true]
      exact res_eq_iff.mp hresGStar.symm hj
    · simp only [hj, iff_false, agreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro heq
      apply hgStarNotBad
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩,
        Finset.mem_filter.mpr ⟨hgStarℋ, heq.symm⟩⟩
  have hne : gStar ≠ f := by
    obtain ⟨g₁, hg₁, hg₁ne⟩ := h𝒯ne
    have hexj : ∃ j : Fin k, f j ≠ g₁ j := by
      by_contra hall
      push Not at hall
      exact hg₁ne (funext hall).symm
    obtain ⟨j₀, hj₀⟩ := hexj
    have hj₀notS : j₀ ∉ S := by
      rw [hS, Finset.mem_sdiff, not_and, not_not]
      intro _
      exact Finset.mem_sup.mpr ⟨g₁, hg₁, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ j₀, fun h ↦ hj₀ (Finset.mem_filter.mp h).2⟩⟩
    intro heq
    have hj₀S : j₀ ∈ S := by
      rw [← hagree, heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩
    exact hj₀notS hj₀S
  exact ⟨gStar, hgStar𝒢, hne, hagree⟩

private noncomputable def pruneList {k m : ℕ} :
    List (Finset (Fin k)) → Finset (Fin k → Fin m) → Finset (Fin k → Fin m)
  | [], 𝒢 => 𝒢
  | S :: L, 𝒢 => pruneList L (pruneStep S 𝒢)

private lemma pruneList_subset {k m : ℕ} (L : List (Finset (Fin k)))
    (𝒢 : Finset (Fin k → Fin m)) : pruneList L 𝒢 ⊆ 𝒢 := by
  induction L generalizing 𝒢 with
  | nil => exact Subset.rfl
  | cons S L ih => exact (ih _).trans (pruneStep_subset S 𝒢)

private lemma card_le_mul_pruneList {k m : ℕ} (hk : 1 ≤ k) (L : List (Finset (Fin k)))
    (hL : ∀ S ∈ L, S ≠ Finset.univ) (𝒢 : Finset (Fin k → Fin m)) :
    #𝒢 ≤ (k ^ 2) ^ L.length * #(pruneList L 𝒢) := by
  induction L generalizing 𝒢 with
  | nil => simp [pruneList]
  | cons S L ih =>
    simp only [List.length_cons, pruneList]
    have h1 := card_le_mul_pruneStep hk (hL S List.mem_cons_self) 𝒢
    have h2 := ih (fun T hT ↦ hL T (List.mem_cons_of_mem S hT)) (pruneStep S 𝒢)
    calc #𝒢 ≤ k ^ 2 * #(pruneStep S 𝒢) := h1
      _ ≤ k ^ 2 * ((k ^ 2) ^ L.length * #(pruneList L (pruneStep S 𝒢))) :=
          Nat.mul_le_mul_left _ h2
      _ = (k ^ 2) ^ (L.length + 1) * #(pruneList L (pruneStep S 𝒢)) := by ring

private lemma pruneList_mem_step {k m : ℕ} (L : List (Finset (Fin k)))
    (𝒢 : Finset (Fin k → Fin m)) {S : Finset (Fin k)} (hS : S ∈ L) :
    ∃ 𝒢' ⊆ 𝒢, pruneList L 𝒢 ⊆ pruneStep S 𝒢' := by
  induction L generalizing 𝒢 with
  | nil => exact False.elim (List.not_mem_nil hS)
  | cons T L ih =>
    rcases List.mem_cons.mp hS with rfl | hSL
    · exact ⟨𝒢, Subset.rfl, pruneList_subset L (pruneStep S 𝒢)⟩
    · obtain ⟨𝒢', h𝒢'sub, hpr⟩ := ih (pruneStep T 𝒢) hSL
      exact ⟨𝒢', h𝒢'sub.trans (pruneStep_subset T 𝒢), hpr⟩

private noncomputable def extColoring {k m : ℕ} (A : Finset (Fin m)) (hA : #A = k)
    (g : ↥(Finset.univ \ A) → Fin k) (x : Fin m) : Fin k :=
  if hx : x ∈ A then (A.equivFin ⟨x, hx⟩).cast hA
  else g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩

private lemma card_le_franklFurediNatConst_mul_pow_fin {h m : ℕ} (hh : 2 ≤ h)
    (hm : 2 * h - 1 ≤ m) {𝒜 : Finset (Finset (Fin m))} (hunif : ∀ A ∈ 𝒜, #A = 2 * h - 1)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → #(A ∩ B) ≠ h - 1) :
    #𝒜 ≤ franklFurediNatConst h * m ^ (h - 1) := by
  classical
  set k : ℕ := 2 * h - 1 with hk_def
  have hk3 : 3 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hkm : k ≤ m := hm
  let Pairs : Finset ((Fin m → Fin k) × (Fin k → Fin m)) :=
    Finset.univ.filter (fun p ↦ Finset.univ.image p.2 ∈ 𝒜 ∧ ∀ i, p.1 (p.2 i) = i)
  let tupleOf : ∀ A ∈ 𝒜, Fin k → Fin m := fun A hA i ↦
    ((A.equivFin).symm (i.cast (hunif A hA).symm)).val
  have htuple_img : ∀ A (hA : A ∈ 𝒜), Finset.univ.image (tupleOf A hA) = A := by
    intro A hA
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, tupleOf]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((A.equivFin).symm (i.cast (hunif A hA).symm)).property
    · intro hx
      refine ⟨(A.equivFin ⟨x, hx⟩).cast (hunif A hA), ?_⟩
      simp
  have htuple_inj : ∀ p₁ p₂ : ↥𝒜, tupleOf p₁.val p₁.property = tupleOf p₂.val p₂.property →
    p₁ = p₂ := by
    intro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ heq
    have himg : Finset.univ.image (tupleOf A₁ hA₁) = Finset.univ.image (tupleOf A₂ hA₂) :=
      congrArg (Finset.univ.image ·) heq
    rw [htuple_img A₁ hA₁, htuple_img A₂ hA₂] at himg
    exact Subtype.ext himg
  let fiberPairs : ↥𝒜 → Finset ((Fin m → Fin k) × (Fin k → Fin m)) := fun p ↦
    Finset.univ.image (fun g : ↥(Finset.univ \ p.val) → Fin k ↦
      (extColoring p.val (hunif p.val p.property) g, tupleOf p.val p.property))
  have hfiber_sub : ∀ p : ↥𝒜, fiberPairs p ⊆ Pairs := by
    rintro ⟨A, hA⟩ q hq
    rw [Finset.mem_image] at hq
    obtain ⟨g, _, rfl⟩ := hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i ↦ ?_⟩
    · rw [htuple_img A hA]
      exact hA
    · have hmem : tupleOf A hA i ∈ A := ((A.equivFin).symm (i.cast (hunif A hA).symm)).property
      simp [extColoring, hmem, tupleOf]
  have hfiber_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ↥𝒜)) fiberPairs := by
    intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [Finset.mem_image] at hq₁ hq₂
    obtain ⟨g₁, _, rfl⟩ := hq₁
    obtain ⟨g₂, _, heq⟩ := hq₂
    exact hne (htuple_inj p₁ p₂ (Prod.mk.inj heq).2.symm)
  have hfiber_card : ∀ p : ↥𝒜, #(fiberPairs p) = k ^ (m - k) := by
    rintro ⟨A, hA⟩
    have hinj : Function.Injective
        (fun g : ↥(Finset.univ \ A) → Fin k ↦
          (extColoring A (hunif A hA) g, tupleOf A hA)) := by
      intro g₁ g₂ heq
      funext ⟨x, hx⟩
      have hxnot : x ∉ A := (Finset.mem_sdiff.mp hx).2
      have hfn := congr_fun (Prod.mk.inj heq).1 x
      simpa [extColoring, hxnot] using hfn
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun]
    simp [hunif A hA]
  have hPairs_lb : #𝒜 * k ^ (m - k) ≤ #Pairs := by
    calc #𝒜 * k ^ (m - k)
        = #(Finset.univ : Finset ↥𝒜) * k ^ (m - k) := by simp
      _ = ∑ p : ↥𝒜, #(fiberPairs p) := by simp [hfiber_card]
      _ = #((Finset.univ : Finset ↥𝒜).biUnion fiberPairs) :=
          (Finset.card_biUnion hfiber_disj).symm
      _ ≤ #Pairs := Finset.card_le_card (Finset.biUnion_subset.mpr fun p _ ↦ hfiber_sub p)
  by_cases h𝒜empty : #𝒜 = 0
  · rw [h𝒜empty]
    exact Nat.zero_le _
  · have h𝒜pos : 0 < #𝒜 := Nat.pos_of_ne_zero h𝒜empty
    let ℱ : (Fin m → Fin k) → Finset (Fin k → Fin m) := fun c ↦
      Finset.univ.filter (fun f ↦ Finset.univ.image f ∈ 𝒜 ∧ ∀ i, c (f i) = i)
    have hPairs_ub : #Pairs ≤ ∑ c : Fin m → Fin k, #(ℱ c) := by
      have hsub : Pairs ⊆ (Finset.univ : Finset (Fin m → Fin k)).biUnion
          (fun c ↦ (ℱ c).image (fun f ↦ (c, f))) := by
        rintro ⟨c, f⟩ hcf
        rw [Finset.mem_filter] at hcf
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hcf.2⟩)⟩
      calc #Pairs
          ≤ #((Finset.univ : Finset (Fin m → Fin k)).biUnion
              (fun c ↦ (ℱ c).image (fun f ↦ (c, f)))) := Finset.card_le_card hsub
        _ ≤ ∑ c : Fin m → Fin k, #((ℱ c).image (fun f ↦ (c, f))) := Finset.card_biUnion_le
        _ ≤ ∑ c : Fin m → Fin k, #(ℱ c) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    have huniv_col : (Finset.univ : Finset (Fin m → Fin k)).Nonempty :=
      ⟨fun _ ↦ ⟨0, hk1⟩, Finset.mem_univ _⟩
    obtain ⟨c₀, _, hc₀max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin m → Fin k)) (fun c ↦ #(ℱ c)) huniv_col
    have h𝒜_ℱ : #𝒜 ≤ k ^ k * #(ℱ c₀) := by
      have hpow : k ^ m = k ^ k * k ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkm]
      have hcard_fn : Fintype.card (Fin m → Fin k) = k ^ m := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hmul : #𝒜 * k ^ (m - k) ≤ k ^ k * #(ℱ c₀) * k ^ (m - k) := by
        calc #𝒜 * k ^ (m - k)
            ≤ #Pairs := hPairs_lb
          _ ≤ ∑ c : Fin m → Fin k, #(ℱ c) := hPairs_ub
          _ ≤ ∑ _c : Fin m → Fin k, #(ℱ c₀) :=
              Finset.sum_le_sum fun c _ ↦ hc₀max c (Finset.mem_univ c)
          _ = k ^ m * #(ℱ c₀) := by rw [Finset.sum_const, Finset.card_univ, hcard_fn, smul_eq_mul]
          _ = k ^ k * #(ℱ c₀) * k ^ (m - k) := by rw [hpow]; ring
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos hk1 (m - k))
    have hℱ_inj : ∀ f ∈ ℱ c₀, Function.Injective f := by
      intro f hf i j hij
      have hrain := (Finset.mem_filter.mp hf).2.2
      rw [← hrain i, ← hrain j, hij]
    have hℱ_inter : ∀ f ∈ ℱ c₀, ∀ g ∈ ℱ c₀, f ≠ g → #(agreeSet f g) ≠ h - 1 := by
      intro f hf g hg hfg
      have hfrain := (Finset.mem_filter.mp hf).2.2
      have hgrain := (Finset.mem_filter.mp hg).2.2
      have himg_ne : Finset.univ.image f ≠ Finset.univ.image g := by
        intro himg
        apply hfg
        ext i
        have hmem : f i ∈ Finset.univ.image g :=
          himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hij : j = i := by rw [← hgrain j, hj, hfrain i]
        rw [← hj, hij]
      have himg_inter :
          (Finset.univ.image f) ∩ (Finset.univ.image g) = (agreeSet f g).image f := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, agreeSet,
          Finset.mem_filter]
        constructor
        · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
          have hij : j = i := by rw [← hgrain j, hj, hfrain i]
          exact ⟨i, hj.symm.trans (congrArg g hij), rfl⟩
        · rintro ⟨i, heq, rfl⟩
          exact ⟨⟨i, rfl⟩, ⟨i, heq.symm⟩⟩
      have hcard_inter :
          #((Finset.univ.image f) ∩ (Finset.univ.image g)) = #(agreeSet f g) := by
        rw [himg_inter, Finset.card_image_of_injective _ (hℱ_inj f hf)]
      rw [← hcard_inter]
      exact hinter _ (Finset.mem_filter.mp hf).2.1 _ (Finset.mem_filter.mp hg).2.1 himg_ne
    let L : List (Finset (Fin k)) :=
      ((Finset.univ : Finset (Finset (Fin k))).erase Finset.univ).toList
    let ℱstar : Finset (Fin k → Fin m) := pruneList L (ℱ c₀)
    have hℱstar_sub : ℱstar ⊆ ℱ c₀ := pruneList_subset L (ℱ c₀)
    have hLlen : L.length ≤ 2 ^ k := by
      rw [Finset.length_toList]
      exact le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (by simp)
    have hℱ_ℱstar : #(ℱ c₀) ≤ k ^ (2 * 2 ^ k) * #ℱstar := by
      have hLne : ∀ S ∈ L, S ≠ Finset.univ := by
        intro S hS
        rw [Finset.mem_toList, Finset.mem_erase] at hS
        exact hS.1
      have h1 := card_le_mul_pruneList hk1 L hLne (ℱ c₀)
      have hpow1 : (k ^ 2) ^ L.length = k ^ (2 * L.length) := by rw [← pow_mul]
      have hpow2 : k ^ (2 * L.length) ≤ k ^ (2 * 2 ^ k) :=
        Nat.pow_le_pow_right hk1 (Nat.mul_le_mul_left 2 hLlen)
      exact h1.trans (by rw [hpow1]; exact Nat.mul_le_mul_right _ hpow2)
    have hℱstar_avoid : ∀ f ∈ ℱstar, ∀ 𝒯 : Finset (Fin k → Fin m),
        𝒯.Nonempty → 𝒯 ⊆ ℱstar.erase f →
        #(Finset.univ \ (𝒯.sup fun g ↦ Finset.univ \ agreeSet f g)) ≠ h - 1 := by
      intro f hf 𝒯 h𝒯ne h𝒯sub
      set S : Finset (Fin k) := Finset.univ \ (𝒯.sup fun g ↦ Finset.univ \ agreeSet f g)
      have hS_eq : S = Finset.univ \ (𝒯.sup fun g ↦ Finset.univ \ agreeSet f g) := rfl
      have h𝒯ne' : ∃ g ∈ 𝒯, g ≠ f := by
        obtain ⟨g, hg⟩ := h𝒯ne
        exact ⟨g, hg, (Finset.mem_erase.mp (h𝒯sub hg)).1⟩
      have hSne : S ≠ Finset.univ := by
        obtain ⟨g₁, hg₁, hg₁ne⟩ := h𝒯ne'
        have hex : ∃ j : Fin k, f j ≠ g₁ j := by
          by_contra hall
          push Not at hall
          exact hg₁ne (funext hall).symm
        obtain ⟨j₀, hj₀⟩ := hex
        intro heq
        have hj₀S : j₀ ∈ S := heq ▸ Finset.mem_univ j₀
        rw [hS_eq, Finset.mem_sdiff] at hj₀S
        exact hj₀S.2 (Finset.mem_sup.mpr ⟨g₁, hg₁, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j₀, fun ha ↦ hj₀ (Finset.mem_filter.mp ha).2⟩⟩)
      have hSL : S ∈ L := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hSne, Finset.mem_univ S⟩)
      obtain ⟨𝒢', h𝒢'sub, hpr⟩ := pruneList_mem_step L (ℱ c₀) hSL
      have h𝒯sub' : 𝒯 ⊆ pruneStep S 𝒢' :=
        h𝒯sub.trans ((Finset.erase_subset f ℱstar).trans hpr)
      obtain ⟨gStar, hgStar𝒢', hgStarNe, hagree⟩ := pruneStep_avoid (hpr hf) h𝒯ne' h𝒯sub' hS_eq
      rw [← hagree]
      exact hℱ_inter f (hℱstar_sub hf) gStar (h𝒢'sub hgStar𝒢') hgStarNe.symm
    have hex_basis : ∀ f ∈ ℱstar,
        ∃ B : Finset (Fin k), #B ≤ h - 1 ∧ ∀ g ∈ ℱstar.erase f, ¬ (B ⊆ agreeSet f g) := by
      intro f hf
      by_contra hno
      push Not at hno
      let ℐ : Finset (Finset (Fin k)) := (ℱstar.erase f).image (agreeSet f)
      let Cands : Finset (Finset (Fin k)) :=
        Finset.univ.filter (fun B ↦ ∀ I ∈ ℐ, ¬ (B ⊆ I))
      have huniv_cand : Finset.univ ∈ Cands := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun I hI hall ↦ ?_⟩
        rw [Finset.mem_image] at hI
        obtain ⟨g, hg, rfl⟩ := hI
        have hgne : g ≠ f := (Finset.mem_erase.mp hg).1
        apply hgne
        funext i
        exact (Finset.mem_filter.mp (hall (Finset.mem_univ i))).2.symm
      obtain ⟨ℬ, hℬmem, hℬmin⟩ :=
        Finset.exists_min_image Cands Finset.card ⟨Finset.univ, huniv_cand⟩
      have hℬavoid : ∀ I ∈ ℐ, ¬ (ℬ ⊆ I) := (Finset.mem_filter.mp hℬmem).2
      have hℬge : h ≤ #ℬ := by
        by_contra hlt
        obtain ⟨g, hg, hℬI⟩ := hno ℬ (by omega)
        exact hℬavoid (agreeSet f g) (Finset.mem_image_of_mem _ hg) hℬI
      obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hℬge
      have hIx_ex : ∀ x : ↥B₀, ∃ I ∈ ℐ, ℬ.erase x.val ⊆ I := by
        intro x
        by_contra hnot
        push Not at hnot
        have herase_mem : ℬ.erase x.val ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hmin := hℬmin (ℬ.erase x.val) herase_mem
        rw [Finset.card_erase_of_mem (hB₀sub x.property)] at hmin
        omega
      let Ix : ↥B₀ → Finset (Fin k) := fun x ↦ (hIx_ex x).choose
      have hIx_mem : ∀ x : ↥B₀, Ix x ∈ ℐ := fun x ↦ (hIx_ex x).choose_spec.1
      have hIx_sub : ∀ x : ↥B₀, ℬ.erase x.val ⊆ Ix x := fun x ↦ (hIx_ex x).choose_spec.2
      have hIx_not : ∀ x : ↥B₀, x.val ∉ Ix x := by
        intro x hx
        have hsub : ℬ ⊆ Ix x := by
          intro y hy
          by_cases hyx : y = x.val
          · exact hyx ▸ hx
          · exact hIx_sub x (Finset.mem_erase.mpr ⟨hyx, hy⟩)
        exact hℬavoid (Ix x) (hIx_mem x) hsub
      let W : Finset (Fin k) := Finset.univ \ ℬ
      have hWle : #W ≤ h - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ ℬ), Finset.card_univ, Fintype.card_fin]
        omega
      let D : ↥B₀ → Finset (Fin k) := fun x ↦ (Finset.univ \ Ix x) \ ℬ
      have hDW : ∀ x : ↥B₀, D x ⊆ W := fun x _ hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
      have hB₀card' : Fintype.card ↥B₀ = h := by rw [Fintype.card_coe, hB₀card]
      obtain ⟨J, hJne, hJeq⟩ :=
        exists_biUnion_card_add_card_eq_aux h hB₀card' (by omega) W hWle D hDW
      have hg_ex : ∀ x : ↥B₀, ∃ g ∈ ℱstar.erase f, agreeSet f g = Ix x := by
        intro x
        have := hIx_mem x
        rwa [Finset.mem_image] at this
      let gx : ↥B₀ → Fin k → Fin m := fun x ↦ (hg_ex x).choose
      have hgx_mem : ∀ x : ↥B₀, gx x ∈ ℱstar.erase f := fun x ↦ (hg_ex x).choose_spec.1
      have hgx_eq : ∀ x : ↥B₀, agreeSet f (gx x) = Ix x := fun x ↦ (hg_ex x).choose_spec.2
      let 𝒯 : Finset (Fin k → Fin m) := J.image gx
      have h𝒯ne : 𝒯.Nonempty := hJne.image gx
      have h𝒯sub : 𝒯 ⊆ ℱstar.erase f := Finset.image_subset_iff.mpr fun x _ ↦ hgx_mem x
      have havoid := hℱstar_avoid f hf 𝒯 h𝒯ne h𝒯sub
      set M : Finset (Fin k) := Finset.univ \ (𝒯.sup fun g ↦ Finset.univ \ agreeSet f g)
      have hcomp : Finset.univ \ M = (J.image Subtype.val) ∪ (J.biUnion D) := by
        ext y
        simp only [M, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), Finset.mem_sup,
          𝒯, Finset.mem_image, Subtype.exists, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_biUnion, D]
        constructor
        · rintro ⟨g, ⟨x, hxB₀, hxJ, rfl⟩, hy⟩
          rw [hgx_eq ⟨x, hxB₀⟩] at hy
          by_cases hyℬ : y ∈ ℬ
          · left
            refine ⟨x, hxB₀, hxJ, ?_⟩
            by_contra hyx
            exact hy (hIx_sub ⟨x, hxB₀⟩ (Finset.mem_erase.mpr ⟨Ne.symm hyx, hyℬ⟩))
          · right
            exact ⟨x, hxB₀, hxJ, hy, hyℬ⟩
        · rintro (⟨x, hxB₀, hxJ, rfl⟩ | ⟨x, hxB₀, hxJ, hyIx, _⟩)
          · refine ⟨gx ⟨x, hxB₀⟩, ⟨x, hxB₀, hxJ, rfl⟩, ?_⟩
            rw [hgx_eq ⟨x, hxB₀⟩]
            exact hIx_not ⟨x, hxB₀⟩
          · refine ⟨gx ⟨x, hxB₀⟩, ⟨x, hxB₀, hxJ, rfl⟩, ?_⟩
            rw [hgx_eq ⟨x, hxB₀⟩]
            exact hyIx
      have hdisj : Disjoint (J.image Subtype.val) (J.biUnion D) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [Finset.mem_image] at hy1
        obtain ⟨x, _, rfl⟩ := hy1
        rw [Finset.mem_biUnion] at hy2
        obtain ⟨z, _, hxz⟩ := hy2
        exact (Finset.mem_sdiff.mp hxz).2 (hB₀sub x.property)
      have hMcomp_card : #(Finset.univ \ M) = h := by
        rw [hcomp, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Subtype.val_injective]
        omega
      have hMcard : #M = h - 1 := by
        have hsub : M ⊆ Finset.univ := Finset.sdiff_subset
        have := Finset.card_sdiff_add_card_eq_card hsub
        rw [hMcomp_card, Finset.card_univ, Fintype.card_fin] at this
        omega
      exact havoid hMcard
    have hℱstar_le : #ℱstar ≤ h * m ^ (h - 1) := by
      let B : ↥ℱstar → Finset (Fin k) := fun f ↦ (hex_basis f.val f.property).choose
      have hBcard : ∀ f : ↥ℱstar, #(B f) ≤ h - 1 :=
        fun f ↦ (hex_basis f.val f.property).choose_spec.1
      have hBavoid : ∀ f : ↥ℱstar, ∀ g ∈ ℱstar.erase f.val, ¬ (B f ⊆ agreeSet f.val g) :=
        fun f ↦ (hex_basis f.val f.property).choose_spec.2
      let Φ : ↥ℱstar → Finset (Fin m) := fun f ↦ (B f).image f.val
      have hΦinj : Function.Injective Φ := by
        intro f g heq
        by_contra hne
        have hgne : g.val ≠ f.val := fun h ↦ hne (Subtype.ext h.symm)
        apply hBavoid f g.val (Finset.mem_erase.mpr ⟨hgne, g.property⟩)
        intro i hi
        have himem : f.val i ∈ Φ g := heq ▸ Finset.mem_image_of_mem f.val hi
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himem
        have hfrain := (Finset.mem_filter.mp (hℱstar_sub f.property)).2.2 i
        have hgrain := (Finset.mem_filter.mp (hℱstar_sub g.property)).2.2 j
        have hij : i = j := by rw [← hfrain, ← hgrain, hj]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj.symm.trans (congrArg g.val hij.symm)⟩
      let Target : Finset (Finset (Fin m)) :=
        (Finset.range h).biUnion (fun j ↦ (Finset.univ : Finset (Fin m)).powersetCard j)
      have hΦsub : (Finset.univ : Finset ↥ℱstar).image Φ ⊆ Target := by
        intro S hS
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hS
        refine Finset.mem_biUnion.mpr ⟨#(Φ f), Finset.mem_range.mpr ?_,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
        exact lt_of_le_of_lt (Finset.card_image_le.trans (hBcard f)) (by omega)
      have hm1 : 1 ≤ m := by omega
      calc #ℱstar
          = #(Finset.univ : Finset ↥ℱstar) := (Fintype.card_coe ℱstar).symm
        _ = #((Finset.univ : Finset ↥ℱstar).image Φ) :=
            (Finset.card_image_of_injective _ hΦinj).symm
        _ ≤ #Target := Finset.card_le_card hΦsub
        _ ≤ ∑ j ∈ Finset.range h, #((Finset.univ : Finset (Fin m)).powersetCard j) :=
            Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.range h, m.choose j := by simp
        _ ≤ ∑ _j ∈ Finset.range h, m ^ (h - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjlt : j ≤ h - 1 := Nat.lt_succ_iff.mp (by rw [Finset.mem_range] at hj; omega)
            exact (Nat.choose_le_pow m j).trans (Nat.pow_le_pow_right hm1 hjlt)
        _ = h * m ^ (h - 1) := by simp
    have hCdef : franklFurediNatConst h = k ^ k * k ^ (2 * 2 ^ k) * h := by
      rw [franklFurediNatConst_def]
      split_ifs with hh1
      · omega
      · rfl
    rw [hCdef]
    calc #𝒜
        ≤ k ^ k * #(ℱ c₀) := h𝒜_ℱ
      _ ≤ k ^ k * (k ^ (2 * 2 ^ k) * #ℱstar) := Nat.mul_le_mul_left _ hℱ_ℱstar
      _ ≤ k ^ k * (k ^ (2 * 2 ^ k) * (h * m ^ (h - 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hℱstar_le)
      _ = (k ^ k * k ^ (2 * 2 ^ k) * h) * m ^ (h - 1) := by ring

/-! ### 4. Main Specialized Frankl–Füredi Theorems -/

/-- **Specialized Frankl–Füredi theorem (`ℕ` bound)**: for any `h ≥ 1`, any finite set `U` of size
`#U ≥ 2 * h - 1`, and any `(2 * h - 1)`-uniform family `𝒜` of subsets of `U` with
`#(A ∩ B) ≠ h - 1` for all distinct `A, B ∈ 𝒜`, we have
`#𝒜 ≤ franklFurediNatConst h * (#U) ^ (h - 1)`. -/
theorem card_le_franklFurediNatConst_mul_pow {α : Type*} [DecidableEq α]
    {h : ℕ} (hh : 1 ≤ h) {U : Finset α} (hm : 2 * h - 1 ≤ #U)
    {𝒜 : Finset (Finset α)} (hsub : ∀ A ∈ 𝒜, A ⊆ U)
    (hunif : ∀ A ∈ 𝒜, #A = 2 * h - 1)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → #(A ∩ B) ≠ h - 1) :
    #𝒜 ≤ franklFurediNatConst h * (#U) ^ (h - 1) := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · simp only [franklFurediNatConst_one, Nat.sub_self, pow_zero, mul_one]
    exact franklFuredi_card_le_of_sized_inter_ne_one (by simpa using hunif) (by simpa using hinter)
  · classical
    set m : ℕ := #U with hm_def
    let e : ↥U ≃ Fin m := U.equivFin
    let mapSet : Finset α → Finset (Fin m) :=
      fun A ↦ (U.attach.filter (fun x ↦ x.val ∈ A)).image e
    have hmap_inj : Set.InjOn mapSet 𝒜 := by
      intro A₁ hA₁ A₂ hA₂ heq
      ext x
      constructor
      · intro hx
        have hxmem : e ⟨x, hsub A₁ hA₁ hx⟩ ∈ mapSet A₂ := by
          rw [← heq]
          exact Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_attach U _, hx⟩)
        obtain ⟨⟨y, hyU⟩, hyf, hye⟩ := Finset.mem_image.mp hxmem
        have hxy : y = x := congrArg Subtype.val (e.injective hye)
        exact hxy ▸ (Finset.mem_filter.mp hyf).2
      · intro hx
        have hxmem : e ⟨x, hsub A₂ hA₂ hx⟩ ∈ mapSet A₁ := by
          rw [heq]
          exact Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_attach U _, hx⟩)
        obtain ⟨⟨y, hyU⟩, hyf, hye⟩ := Finset.mem_image.mp hxmem
        have hxy : y = x := congrArg Subtype.val (e.injective hye)
        exact hxy ▸ (Finset.mem_filter.mp hyf).2
    have hmap_card : ∀ A ⊆ U, #(mapSet A) = #A := by
      intro A hAU
      rw [Finset.card_image_of_injective _ e.injective]
      have hbij : (U.attach.filter (fun x ↦ x.val ∈ A)).image Subtype.val = A := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun ⟨y, _, hyA, hyx⟩ ↦ hyx ▸ hyA, fun hxA ↦ ⟨x, hAU hxA, hxA, rfl⟩⟩
      have hcard_eq : #(U.attach.filter (fun x ↦ x.val ∈ A)) =
          #((U.attach.filter (fun x ↦ x.val ∈ A)).image Subtype.val) :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      rw [hcard_eq, hbij]
    have hmap_inter : ∀ A : Finset α, ∀ B : Finset α, mapSet A ∩ mapSet B = mapSet (A ∩ B) := by
      intro A B
      ext y
      simp only [mapSet, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
        obtain rfl : x₁ = x₂ := e.injective heq.symm
        exact ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩
      · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
        exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
    let 𝒜' : Finset (Finset (Fin m)) := 𝒜.image mapSet
    have hunif' : ∀ A' ∈ 𝒜', #A' = 2 * h - 1 := by
      intro A' hA'
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      rw [hmap_card A (hsub A hA), hunif A hA]
    have hinter' : ∀ A' ∈ 𝒜', ∀ B' ∈ 𝒜', A' ≠ B' → #(A' ∩ B') ≠ h - 1 := by
      intro A' hA' B' hB' hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      have hABne : A ≠ B := fun h ↦ hne (congrArg mapSet h)
      rw [hmap_inter A B, hmap_card (A ∩ B) (Finset.inter_subset_left.trans (hsub A hA))]
      exact hinter A hA B hB hABne
    have hle := card_le_franklFurediNatConst_mul_pow_fin hh2 hm hunif' hinter'
    rwa [Finset.card_image_of_injOn hmap_inj] at hle

/-- **Specialized Frankl–Füredi theorem (`ℝ` bound)**: for every integer `h ≥ 1`, with the
explicit constant `C_h = franklFurediConst h > 0` (`C_1 = 1`), any `(2h - 1)`-uniform family `𝒜`
of subsets of a finite set `U` of size `m ≥ 2h - 1` avoiding pairwise intersection size `h - 1`
satisfies `(#𝒜 : ℝ) ≤ franklFurediConst h * (#U : ℝ) ^ (h - 1)`. -/
theorem franklFuredi_card_le_of_sized_inter_ne {α : Type*} [DecidableEq α]
    {h : ℕ} (hh : 1 ≤ h) {U : Finset α} (hm : 2 * h - 1 ≤ #U)
    {𝒜 : Finset (Finset α)} (hsub : ∀ A ∈ 𝒜, A ⊆ U)
    (hunif : ∀ A ∈ 𝒜, #A = 2 * h - 1)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → #(A ∩ B) ≠ h - 1) :
    (#𝒜 : ℝ) ≤ franklFurediConst h * (#U : ℝ) ^ (h - 1) := by
  have hnat := card_le_franklFurediNatConst_mul_pow hh hm hsub hunif hinter
  have hreal : (#𝒜 : ℝ) ≤ ((franklFurediNatConst h * (#U) ^ (h - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  simpa [franklFurediConst] using hreal

/-- Existential form of the specialized Frankl–Füredi theorem: for every integer `h ≥ 1`, there
exists `C > 0` (`C = 1` when `h = 1`) such that every `(2h - 1)`-uniform family `𝒜` on a finite
set `U` of size `#U ≥ 2h - 1` with `#(A ∩ B) ≠ h - 1` for all distinct `A, B ∈ 𝒜` satisfies
`(#𝒜 : ℝ) ≤ C * (#U : ℝ) ^ (h - 1)`. -/
theorem exists_pos_franklFuredi_bound {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ (h = 1 → C = 1) ∧
      ∀ {α : Type*} [DecidableEq α] {U : Finset α} (_hm : 2 * h - 1 ≤ #U)
        {𝒜 : Finset (Finset α)} (_hsub : ∀ A ∈ 𝒜, A ⊆ U)
        (_hunif : ∀ A ∈ 𝒜, #A = 2 * h - 1)
        (_hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → #(A ∩ B) ≠ h - 1),
        (#𝒜 : ℝ) ≤ C * (#U : ℝ) ^ (h - 1) :=
  ⟨franklFurediConst h, franklFurediConst_pos h, fun h1 ↦ h1 ▸ franklFurediConst_one,
    fun {_} [_] {_} hm {_} hsub hunif hinter ↦
      franklFuredi_card_le_of_sized_inter_ne hh hm hsub hunif hinter⟩

/-! ### 5. Non-Vacuity and Maximality Witness -/

/-- Concrete attainment and maximality witness on `Fin 4` at `h = 2` (`2h - 1 = 3`, avoiding
intersection size `1`): the full `3`-uniform family on `Fin 4` has cardinality `4 = 4^{2 - 1}` and
avoids pairwise intersection size `1`, while adjoining a fourth coordinate `4` inside `Fin 5` via
`{0, 1, 4}` and `{1, 2, 3}` produces intersection `{1}` of cardinality `1`. -/
theorem exists_nontrivial_franklFuredi_witness_fin_four :
    ∃ 𝒮 : Finset (Finset (Fin 4)),
      #𝒮 = 4 ∧
      (∀ A ∈ 𝒮, #A = 3) ∧
      (∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → #(A ∩ B) ≠ 1) ∧
      ({0, 1, 2} : Finset (Fin 4)) ∈ 𝒮 ∧
      #(({0, 1, 4} : Finset (Fin 5)) ∩ ({1, 2, 3} : Finset (Fin 5))) = 1 := by
  refine ⟨(Finset.univ : Finset (Fin 4)).powersetCard 3, ?_⟩
  decide

end Finset
